"""
RobloxClient - cliente desktop para Roblox (tkinter; Pillow so para Textures e imagem do loading).

Abas:
  Info         - versao, dono, linguagem e se e open source
  Perfil       - busca usuario pelo nome (id, criacao, amigos, seguidores, avatar)
  Favoritos    - jogos salvos em %APPDATA%\\RobloxClient\\config.json
  Games        - populares e busca sem limite fixo (paginas), tela de detalhes; pausa se o app
                 passar de USAGE_LIMIT% de RAM ou CPU
  FastFlags    - editor de ClientSettings\\ClientAppSettings.json (slider de FPS/uncap, API grafica, flags livres)
  Textures     - recolore as imagens de content\\textures (backup + restaurar). Precisa de Pillow
  Skybox       - troca os sky512* de PlatformContent\\pc\\textures\\sky pelos de uma pasta de skybox (backup + restaurar)
  Roblox       - versoes com RobloxPlayerBeta.exe, logo (icone do exe) e botao Launch
  Exploiting   - https://wearedevs.net/ dentro do app (pywebview + WebView2); liga/desliga o
                 bloqueio de anuncios e o bloqueio de downloads

Pastas ao lado do script/exe (ou embutidas com --add-data):
  Roblox Profiles\\ - criada sozinha; cada usuario buscado na aba Perfil tem o avatar gravado aqui
                     ("Salvar imagem" salva uma copia onde voce escolher)
  fonts\\     - coloque aqui o .ttf da Fredoka One (carregada so para este programa)
  settings\\  - imagem usada na tela de loading (png/gif; com Pillow tambem jpg/webp/bmp)

Dependencias opcionais: pip install pillow (Textures e imagem do loading)
                        pip install pywebview (aba Exploiting, so Windows)

Build completo:
  pyinstaller --onefile --windowed --name RobloxClient --add-data "fonts;fonts" --add-data "settings;settings" roblox_client.py

Usa apenas APIs publicas do Roblox e o deep link roblox://  (precisa do Roblox instalado).
"""
import base64
import collections
import concurrent.futures
import gc
import importlib.util
import io
import json
import math
import os
import re
import shutil
import struct
import subprocess
import sys
import threading
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
import uuid
import webbrowser
import zlib
import tkinter as tk
import tkinter.font as tkfont
from tkinter import colorchooser, filedialog, messagebox, ttk

try:  # aba Textures: pip install pillow
    from PIL import Image, ImageChops
    HAVE_PIL = True
except ImportError:
    HAVE_PIL = False

APP = "RobloxClient"
APP_VERSION = "1.0"
APP_OWNER = "D4shie"
SKY_SRC_DEFAULT = os.path.join(os.path.expanduser("~"), "Downloads", "dist", "skybox")
EXPLOIT_URL = "https://wearedevs.net/"
UA = f"Mozilla/5.0 RobloxClient/{APP_VERSION}"
VERSIONS_DIR = os.path.join(
    os.environ.get("LOCALAPPDATA", r"C:\Users\pedro\AppData\Local"), "Roblox", "Versions")


def find_installs():
    """Pastas em Versions\\ que tem RobloxPlayerBeta.exe, da mais recente para a mais antiga."""
    out = []
    try:
        names = os.listdir(VERSIONS_DIR)
    except OSError:
        return out
    for n in names:
        d = os.path.join(VERSIONS_DIR, n)
        exe = os.path.join(d, "RobloxPlayerBeta.exe")
        if os.path.isdir(d) and os.path.isfile(exe):
            out.append({
                "folder": n,
                "dir": d,
                "exe": exe,
                "mtime": os.path.getmtime(exe),
                "size": os.path.getsize(exe),
                "content": os.path.isdir(os.path.join(d, "content")),
            })
    out.sort(key=lambda x: x["mtime"], reverse=True)
    return out


def flags_path(install_dir):
    return os.path.join(install_dir, "ClientSettings", "ClientAppSettings.json")


def write_flags(install_dir, flags):
    path = flags_path(install_dir)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(flags, f, indent=2)


def parse_val(text):
    t = text.strip()
    if t.lower() in ("true", "false"):
        return t.capitalize()  # Roblox usa "True"/"False" como string
    if t.lstrip("-").isdigit():
        return int(t)
    return t


FPS_MIN, FPS_MAX, FPS_UNCAP = 30, 360, 9999
TARGET_NEWEST = "(mais recente)"


def read_flags(install_dir):
    """Le ClientSettings\\ClientAppSettings.json (ou o primeiro .json da pasta). -> (caminho, dict)"""
    d = os.path.join(install_dir, "ClientSettings")
    cands = [flags_path(install_dir)]
    if os.path.isdir(d):
        cands += [os.path.join(d, n) for n in sorted(os.listdir(d)) if n.lower().endswith(".json")]
    for c in cands:
        if os.path.isfile(c):
            with open(c, "r", encoding="utf-8") as f:
                data = json.load(f)
            if not isinstance(data, dict):
                raise ValueError(f"{os.path.basename(c)} nao e um objeto JSON")
            return c, data
    raise FileNotFoundError("Nenhum .json em ClientSettings")


# ---- icone do .exe (parser de recursos PE, so stdlib)
def _u16(b, o):
    return struct.unpack_from("<H", b, o)[0]


def _u32(b, o):
    return struct.unpack_from("<I", b, o)[0]


def _png(w, h, rows):
    def chunk(t, d):
        return struct.pack(">I", len(d)) + t + d + struct.pack(">I", zlib.crc32(t + d) & 0xFFFFFFFF)
    raw = b"".join(b"\0" + r for r in rows)
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 6, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(raw)) + chunk(b"IEND", b""))


def _dib32_to_png(d):
    hs = _u32(d, 0)
    w = struct.unpack_from("<i", d, 4)[0]
    h = struct.unpack_from("<i", d, 8)[0] // 2          # altura inclui a mascara AND
    bpp, comp = _u16(d, 14), _u32(d, 16)
    if bpp != 32 or comp not in (0, 3) or w <= 0 or h <= 0:
        return None
    off = hs + (12 if comp == 3 and hs == 40 else 0)
    rows = []
    for y in range(h):
        src = d[off + (h - 1 - y) * w * 4: off + (h - y) * w * 4]
        if len(src) < w * 4:
            return None
        out = bytearray(w * 4)
        out[0::4], out[1::4], out[2::4], out[3::4] = src[2::4], src[1::4], src[0::4], src[3::4]
        rows.append(out)
    if not any(r[3::4].count(0) != w for r in rows):     # alpha todo zero -> opaco
        for r in rows:
            r[3::4] = b"\xff" * w
    return _png(w, h, [bytes(r) for r in rows])


def exe_icon_png(path):
    """Maior icone (PNG ou DIB 32bpp) do .exe como bytes PNG; None se nao der."""
    try:
        with open(path, "rb") as f:
            b = f.read()
        if b[:2] != b"MZ":
            return None
        pe = _u32(b, 0x3C)
        if b[pe:pe + 4] != b"PE\0\0":
            return None
        nsec, optsz, opt = _u16(b, pe + 6), _u16(b, pe + 20), pe + 24
        ddoff = opt + (112 if _u16(b, opt) == 0x20B else 96)
        rsrc = _u32(b, ddoff + 16)
        if not rsrc:
            return None
        secs = []
        for i in range(nsec):
            o = opt + optsz + i * 40
            secs.append((_u32(b, o + 12), max(_u32(b, o + 8), _u32(b, o + 16)), _u32(b, o + 20)))

        def off_of(rva):
            for va, sz, raw in secs:
                if va <= rva < va + sz:
                    return rva - va + raw
            raise ValueError("RVA fora das secoes")

        base = off_of(rsrc)

        def entries(doff):
            d = base + doff
            for i in range(_u16(b, d + 12) + _u16(b, d + 14)):
                yield _u32(b, d + 16 + i * 8), _u32(b, d + 20 + i * 8)

        def find(doff, ident):
            for name, val in entries(doff):
                if name == ident:
                    return val
            return None

        def leaf(val):
            while val & 0x80000000:
                first = next(entries(val & 0x7FFFFFFF), None)
                if first is None:
                    return None
                val = first[1]
            de = base + val
            o = off_of(_u32(b, de))
            return b[o:o + _u32(b, de + 4)]

        grp, ico = find(0, 14), find(0, 3)
        if grp is None or ico is None:
            return None
        gdata = leaf(grp)
        if not gdata:
            return None
        cands = []
        for i in range(_u16(gdata, 4)):
            e = 6 + i * 14
            cands.append((_u16(gdata, e + 6) == 32, gdata[e] or 256, _u16(gdata, e + 12)))
        for _is32, _w, icon_id in sorted(cands, reverse=True):
            val = find(ico & 0x7FFFFFFF, icon_id)
            data = leaf(val) if val is not None else None
            if not data:
                continue
            if data[:8] == b"\x89PNG\r\n\x1a\n":
                return data
            png = _dib32_to_png(data)
            if png:
                return png
    except (OSError, ValueError, struct.error, IndexError, zlib.error):
        return None
    return None
CFG_DIR = os.path.join(os.environ.get("APPDATA", os.path.expanduser("~")), APP)
CFG_FILE = os.path.join(CFG_DIR, "config.json")


# ----------------------------------------------------------------- rede
def http(url, data=None, timeout=15):
    headers = {"User-Agent": UA, "Accept": "application/json"}
    body = None
    if data is not None:
        body = json.dumps(data).encode()
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=body, headers=headers)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.read()
    except urllib.error.HTTPError as e:
        if e.code == 429:
            raise RuntimeError("Rate limit (429). Espere alguns segundos e tente de novo.")
        raise RuntimeError(f"HTTP {e.code} ao acessar {url}")
    except urllib.error.URLError as e:
        raise RuntimeError(f"Sem conexao: {e.reason}")


def jget(url, data=None):
    return json.loads(http(url, data))


# ----------------------------------------------------------------- games (APIs publicas, sem login)
EXPLORE = "https://apis.roblox.com/explore-api/v1/"
POPULAR_SORTS = ("top-playing-now", "top-trending", "up-and-coming")
ICON_CACHE_MAX = 200   # imagens guardadas na memoria; as demais sao baixadas de novo se precisar
PAGE_DELAY = 0.6       # intervalo entre paginas, para nao tomar rate limit
USAGE_LIMIT = 10.0     # % de RAM ou CPU do PC usada pelo app que dispara a pausa


def parse_games(items, seen):
    """Normaliza itens da API: so com universeId e rootPlaceId, sem repetir o que esta em 'seen'."""
    out = []
    for g in items:
        uni, place = g.get("universeId"), g.get("rootPlaceId")
        if not uni or not place or uni in seen:
            continue
        seen.add(uni)
        out.append({"universeId": uni, "placeId": place, "name": g.get("name") or f"Place {place}"})
    return out


def search_page(query, session, cursor):
    """Uma pagina da busca. cursor "" = primeira. -> (itens, proximo cursor ou None)"""
    url = ("https://apis.roblox.com/search-api/omni-search?searchQuery="
           f"{urllib.parse.quote(query)}&sessionId={session}&pageType=all")
    if cursor:
        url += "&pageToken=" + urllib.parse.quote(cursor)
    r = jget(url)
    items = [c for group in (r.get("searchResults") or [])
             if group.get("contentGroupType", "Game") == "Game"
             for c in (group.get("contents") or [])]
    nxt = r.get("nextPageToken") or None
    return items, (nxt if nxt != cursor else None)


def popular_page(session, cursor):
    """Populares: primeiro as listas de POPULAR_SORTS, depois as demais categorias dos Charts.
    cursor = ("sort", indice) ou ("charts", token). -> (itens, proximo cursor ou None)"""
    kind, value = cursor
    common = f"sessionId={session}&device=computer&country=all"
    if kind == "sort":
        nxt = ("sort", value + 1) if value + 1 < len(POPULAR_SORTS) else ("charts", "")
        r = jget(f"{EXPLORE}get-sort-content?{common}&sortId={POPULAR_SORTS[value]}")
        return r.get("games") or [], nxt
    url = f"{EXPLORE}get-sorts?{common}"
    if value:
        url += "&sortsPageToken=" + urllib.parse.quote(value)
    r = jget(url)
    items = [g for sort in (r.get("sorts") or []) for g in (sort.get("games") or [])]
    token = r.get("nextSortsPageToken") or None
    return items, (("charts", token) if token and token != value else None)


def icon_urls(games):
    """{universeId: url do icone}, em blocos de 50. Bloco que falhar fica sem imagem."""
    out = {}
    for i in range(0, len(games), 50):
        ids = ",".join(str(g["universeId"]) for g in games[i:i + 50])
        try:
            r = jget(f"https://thumbnails.roblox.com/v1/games/icons?universeIds={ids}"
                     "&returnPolicy=PlaceHolder&size=150x150&format=Png&isCircular=false")
        except (RuntimeError, ValueError, OSError):
            continue
        out.update({d["targetId"]: d["imageUrl"] for d in r.get("data") or [] if d.get("imageUrl")})
    return out


def attach_icons(games):
    urls = icon_urls(games)
    for g in games:
        g["icon"] = urls.get(g["universeId"])
    return games


# ---- uso de RAM/CPU do proprio app (so biblioteca padrao)
def ram_percent():
    """% da RAM fisica do PC ocupada por este processo; None se nao der para medir."""
    try:
        if sys.platform.startswith("win"):
            import ctypes
            from ctypes import wintypes

            class Counters(ctypes.Structure):
                _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD)] + [
                    (n, ctypes.c_size_t) for n in (
                        "PeakWorkingSetSize", "WorkingSetSize", "QuotaPeakPagedPoolUsage",
                        "QuotaPagedPoolUsage", "QuotaPeakNonPagedPoolUsage",
                        "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage")]

            class MemStatus(ctypes.Structure):
                _fields_ = [("dwLength", wintypes.DWORD), ("dwMemoryLoad", wintypes.DWORD)] + [
                    (n, ctypes.c_ulonglong) for n in (
                        "ullTotalPhys", "ullAvailPhys", "ullTotalPageFile", "ullAvailPageFile",
                        "ullTotalVirtual", "ullAvailVirtual", "ullAvailExtendedVirtual")]

            k32 = ctypes.WinDLL("kernel32", use_last_error=True)
            k32.GetCurrentProcess.restype = wintypes.HANDLE
            k32.K32GetProcessMemoryInfo.argtypes = [wintypes.HANDLE, ctypes.c_void_p, wintypes.DWORD]
            pmc = Counters()
            pmc.cb = ctypes.sizeof(pmc)
            mem = MemStatus()
            mem.dwLength = ctypes.sizeof(mem)
            if not k32.K32GetProcessMemoryInfo(k32.GetCurrentProcess(), ctypes.byref(pmc), pmc.cb):
                return None
            if not k32.GlobalMemoryStatusEx(ctypes.byref(mem)):
                return None
            return 100.0 * pmc.WorkingSetSize / mem.ullTotalPhys
        with open("/proc/self/statm", encoding="ascii") as f:
            resident = int(f.read().split()[1])
        return 100.0 * resident / os.sysconf("SC_PHYS_PAGES")  # type: ignore[attr-defined]
    except (OSError, AttributeError, ValueError, ZeroDivisionError):
        return None


class UsageGuard:
    """Mede RAM e CPU do app (CPU = media desde a ultima medida, sobre todos os nucleos)."""

    def __init__(self, limit=USAGE_LIMIT):
        self.limit = limit
        self.last = (time.monotonic(), time.process_time())
        self.cpu = 0.0

    def sample(self):
        now, used = time.monotonic(), time.process_time()
        wall = now - self.last[0]
        if wall >= 1.0:  # janelas curtas dao medida instavel
            self.cpu = 100.0 * (used - self.last[1]) / wall / (os.cpu_count() or 1)
            self.last = (now, used)
        return ram_percent() or 0.0, self.cpu

    def wait(self, cancelled, on_pause, min_pause=3, max_pause=20):
        """Se RAM ou CPU chegar no limite, pausa. Volta quando cair abaixo de 90% do limite
        (apos min_pause s) ou ao fim de max_pause s, para o carregamento nunca travar de vez."""
        ram, cpu = self.sample()
        if ram < self.limit and cpu < self.limit:
            return False
        for second in range(1, max_pause + 1):
            if cancelled():
                break
            on_pause(ram, cpu)
            time.sleep(1)
            ram, cpu = self.sample()
            if second >= min_pause and ram < self.limit * 0.9 and cpu < self.limit * 0.9:
                break
        return True


def load_pages(fetch, cursor, seen, publish, cancelled, pause, sleep=time.sleep):
    """Pede paginas ate a API acabar. publish(novos) a cada pagina com jogos novos.
    Erros sao repetidos com espera crescente. -> None se terminou/cancelou, ou o erro final."""
    fails = stale = 0
    while cursor is not None and not cancelled():
        pause()
        sleep(PAGE_DELAY)
        if cancelled():
            break
        try:
            items, nxt = fetch(cursor)
        except Exception as e:  # noqa: BLE001
            fails += 1
            if fails >= 5:
                return str(e)
            for _ in range(2 ** fails):  # 2, 4, 8, 16 s
                if cancelled():
                    return None
                sleep(1)
            continue
        fails, cursor = 0, nxt
        new = parse_games(items, seen)
        stale = 0 if new else stale + 1
        if new:
            publish(attach_icons(new))
        if stale >= 10:  # 10 paginas seguidas so com repetidos: a API esta andando em circulos
            break
    return None


def download_icon(url):
    """Bytes da imagem, ou None se nao houver url ou o download falhar."""
    if not url:
        return None
    try:
        return http(url)
    except Exception:  # noqa: BLE001 - uma imagem ruim nao para as outras
        return None


def game_details(game):
    """Tudo da tela do jogo. Cada parte falha sozinha; as que falharem vao em 'errors'."""
    uni = game["universeId"]
    out = {"info": {}, "votes": {}, "banner": None, "errors": []}

    def info():
        out["info"] = jget(f"https://games.roblox.com/v1/games?universeIds={uni}")["data"][0]

    def votes():
        out["votes"] = jget(f"https://games.roblox.com/v1/games/votes?universeIds={uni}")["data"][0]

    def banner():
        r = jget(f"https://thumbnails.roblox.com/v1/games/multiget/thumbnails?universeIds={uni}"
                 "&countPerUniverse=1&defaults=true&size=480x270&format=Png&isCircular=false")
        out["banner"] = http(r["data"][0]["thumbnails"][0]["imageUrl"])

    for label, fn in (("informacoes", info), ("likes", votes), ("banner", banner)):
        try:
            fn()
        except Exception as e:  # noqa: BLE001
            out["errors"].append(f"{label}: {e}")
    return out


def fmt_num(n):
    return f"{n:,}".replace(",", ".") if isinstance(n, int) else "?"


def detail_rows(game, d):
    """Linhas (rotulo, valor) da tela do jogo."""
    info, votes = d["info"], d["votes"]
    up, down = votes.get("upVotes"), votes.get("downVotes")
    ratio = "?"
    if isinstance(up, int) and isinstance(down, int) and up + down:
        ratio = f"{100 * up / (up + down):.0f}%"

    def date(key):
        v = info.get(key) or ""
        return f"{v[8:10]}/{v[5:7]}/{v[:4]}" if len(v) >= 10 else "?"

    return [
        ("Online agora", fmt_num(info.get("playing"))),
        ("Likes", fmt_num(up)),
        ("Dislikes", fmt_num(down)),
        ("Aprovacao", ratio),
        ("Visitas", fmt_num(info.get("visits"))),
        ("Favoritos", fmt_num(info.get("favoritedCount"))),
        ("Max. por servidor", fmt_num(info.get("maxPlayers"))),
        ("Criador", (info.get("creator") or {}).get("name") or "?"),
        ("Genero", info.get("genre_l1") or info.get("genre") or "?"),
        ("Criado em", date("created")),
        ("Atualizado em", date("updated")),
        ("Place ID", str(game["placeId"])),
        ("Universe ID", str(game["universeId"])),
    ]


# ----------------------------------------------------------------- config
def load_cfg():
    try:
        with open(CFG_FILE, "r", encoding="utf-8") as f:
            cfg = json.load(f)
        cfg.setdefault("favorites", [])
        cfg.setdefault("fastflags", {})
        cfg.setdefault("flags_on_launch", False)
        if not isinstance(cfg.get("skybox_src"), str) or not cfg["skybox_src"]:
            cfg["skybox_src"] = SKY_SRC_DEFAULT
        cfg["web_adblock"] = bool(cfg.get("web_adblock", True))                  # aba Exploiting
        cfg["web_block_downloads"] = bool(cfg.get("web_block_downloads", True))  # (padrao: ligados)
        cfg["pinned_profiles"] = [
            p for p in cfg.get("pinned_profiles", [])
            if isinstance(p, dict) and isinstance(p.get("id"), int) and isinstance(p.get("name"), str)]
        return cfg
    except (OSError, ValueError):
        return {"favorites": [], "fastflags": {}, "flags_on_launch": False, "pinned_profiles": [],
                "web_adblock": True, "web_block_downloads": True, "skybox_src": SKY_SRC_DEFAULT}


def save_cfg(cfg):
    try:
        os.makedirs(CFG_DIR, exist_ok=True)
        with open(CFG_FILE, "w", encoding="utf-8") as f:
            json.dump(cfg, f, indent=2, ensure_ascii=False)
    except OSError as e:
        messagebox.showerror(APP, f"Nao consegui salvar a config:\n{e}")


# ----------------------------------------------------------------- launch
def launch(place_id, job_id=None):
    url = f"roblox://experiences/start?placeId={place_id}"
    if job_id:
        url += f"&gameInstanceId={job_id}"
    if sys.platform.startswith("win"):
        try:
            os.startfile(url)  # type: ignore[attr-defined]
        except OSError as e:
            messagebox.showerror(APP, f"Nao consegui abrir o Roblox:\n{e}")
    else:
        messagebox.showinfo(APP, f"Abra este link no Roblox:\n{url}")


# ----------------------------------------------------------------- UI
# ---- Textures: recolorir imagens mantendo nome, formato, tamanho e transparencia
ROOT_GROUP = "(raiz)"
TEX_PNG = {".png"}
TEX_OTHER = {".jpg", ".jpeg", ".tga", ".bmp"}
TEX_FMT = {".png": "PNG", ".jpg": "JPEG", ".jpeg": "JPEG", ".tga": "TGA", ".bmp": "BMP"}
TEX_BACKUP_ROOT = os.path.join(CFG_DIR, "texture_backup")


def recolor_image(src, dst, rgb, mode):
    """Le src e grava em dst (mesmo caminho/nome/extensao/tamanho do original).
    mode 'solid' = cor chapada; 'tint' = multiplica a cor pela luminosidade. Alpha e preservado."""
    with Image.open(src) as im:
        im.load()
        has_alpha = "A" in im.getbands() or "transparency" in im.info
        rgba = im.convert("RGBA")
    ext = os.path.splitext(dst)[1].lower()
    solid = Image.new("RGB", rgba.size, tuple(rgb))
    base = ImageChops.multiply(rgba.convert("L").convert("RGB"), solid) if mode == "tint" else solid
    if has_alpha and ext in (".png", ".tga"):
        base = base.convert("RGBA")
        base.putalpha(rgba.getchannel("A"))
    tmp = dst + ".tmp"
    base.save(tmp, format=TEX_FMT[ext], **({"quality": 95} if TEX_FMT[ext] == "JPEG" else {}))
    os.replace(tmp, dst)  # troca atomica: nunca deixa arquivo pela metade


def scan_textures(tex_dir, groups, exclude_words, include_other):
    exts = TEX_PNG | (TEX_OTHER if include_other else set())
    words = [w.strip().lower() for w in exclude_words.split(",") if w.strip()]
    files = []
    st = {"png": 0, "outros": 0, "ignorados": 0, "nao_suportados": {}}

    def consider(path):
        ext = os.path.splitext(path)[1].lower()
        if ext in exts:
            rel = os.path.relpath(path, tex_dir).lower()
            if any(w in rel for w in words):
                st["ignorados"] += 1
                return
            files.append(path)
            st["png" if ext == ".png" else "outros"] += 1
        else:
            k = ext or "(sem extensao)"
            st["nao_suportados"][k] = st["nao_suportados"].get(k, 0) + 1

    for g in groups:
        if g == ROOT_GROUP:
            for n in sorted(os.listdir(tex_dir)):
                if os.path.isfile(os.path.join(tex_dir, n)):
                    consider(os.path.join(tex_dir, n))
        else:
            for dp, _dn, fns in os.walk(os.path.join(tex_dir, g)):
                for n in sorted(fns):
                    consider(os.path.join(dp, n))
    return files, st


def apply_textures(install_dir, folder, files, rgb, mode, progress):
    """Faz backup do original (so na 1a vez) e recolore SEMPRE a partir do backup."""
    ok, errs = 0, []
    for i, path in enumerate(files, 1):
        rel = os.path.relpath(path, install_dir)
        try:
            bk = os.path.join(TEX_BACKUP_ROOT, folder, rel)
            if not os.path.exists(bk):
                os.makedirs(os.path.dirname(bk), exist_ok=True)
                shutil.copy2(path, bk)
            recolor_image(bk, path, rgb, mode)
            ok += 1
        except Exception as e:  # noqa: BLE001 - um arquivo ruim nao para o resto
            errs.append(f"{rel}: {e}")
        progress(i, len(files))
    return ok, errs


def restore_textures(install_dir, folder, progress, backup_root=TEX_BACKUP_ROOT):
    root = os.path.join(backup_root, folder)
    items = []
    for dp, _dn, fns in os.walk(root):
        items += [os.path.join(dp, n) for n in fns]
    ok, errs = 0, []
    for i, bk in enumerate(items, 1):
        rel = os.path.relpath(bk, root)
        try:
            shutil.copy2(bk, os.path.join(install_dir, rel))
            ok += 1
        except OSError as e:
            errs.append(f"{rel}: {e}")
        progress(i, len(items))
    return ok, errs


# ---- Skybox: troca os sky512* da versao pelos arquivos de uma pasta (backup + restaurar)
SKY_REL = os.path.join("PlatformContent", "pc", "textures", "sky")
SKY_PREFIX = "sky512"
SKY_BACKUP_ROOT = os.path.join(CFG_DIR, "skybox_backup")
SKY_PREV_W, SKY_PREV_H = 360, 200  # tamanho maximo da previa na aba


def sky_dir(install_dir):
    return os.path.join(install_dir, SKY_REL)


def sky_targets(install_dir):
    """sky512* que existem na versao: {nome_minusculo: caminho}."""
    d, out = sky_dir(install_dir), {}
    try:
        names = sorted(os.listdir(d))
    except OSError:
        return out
    for n in names:
        if n.lower().startswith(SKY_PREFIX) and os.path.isfile(os.path.join(d, n)):
            out[n.lower()] = os.path.join(d, n)
    return out


def sky_sets(src_root):
    """Subpastas de src_root; cada uma e um skybox."""
    try:
        return sorted(n for n in os.listdir(src_root) if os.path.isdir(os.path.join(src_root, n)))
    except OSError:
        return []


def sky_set_files(set_dir):
    """sky512* de um skybox, tambem dentro de subpastas: {nome_minusculo: caminho}.
    Se o mesmo nome aparecer mais de uma vez, vale o primeiro achado (a raiz vem antes)."""
    found = {}
    for dp, dn, fns in os.walk(set_dir):
        dn.sort()
        for n in sorted(fns):
            if n.lower().startswith(SKY_PREFIX) and n.lower() not in found:
                found[n.lower()] = os.path.join(dp, n)
    return found


def sky_screenshot(set_dir):
    """Previa do skybox: imagem chamada "! SCREENSHOT" (qualquer extensao de imagem). Aceita nomes que
    so contenham "screenshot"; o nome exato e a raiz da pasta tem prioridade. None se nao houver."""
    best = None
    for dp, dn, fns in os.walk(set_dir):
        dn.sort()
        depth = os.path.relpath(dp, set_dir).count(os.sep) + (0 if dp == set_dir else 1)
        for n in sorted(fns):
            stem, ext = os.path.splitext(n)
            if ext.lower() not in IMG_EXTS:
                continue
            norm = re.sub(r"[^a-z0-9]", "", stem.lower())
            if "screenshot" not in norm:
                continue
            key = (norm != "screenshot", depth, n.lower())
            if best is None or key < best[0]:
                best = (key, os.path.join(dp, n))
    return best[1] if best else None


def apply_skybox(install_dir, folder, set_dir):
    """Copia, por cima dos sky512* da versao, os de mesmo nome do skybox. O original vai para
    backup so na 1a vez. Arquivo que o skybox nao traz volta ao original (se houver backup),
    assim o resultado e sempre "este skybox + originais"."""
    targets, src = sky_targets(install_dir), sky_set_files(set_dir)
    res = {"ok": [], "kept": [], "errs": [], "total": len(targets),
           "extras": sorted(os.path.basename(src[k]) for k in src if k not in targets),
           "game_names": sorted(os.path.basename(p) for p in targets.values()),
           "set_names": sorted(os.path.basename(p) for p in src.values())}
    for k, dst in targets.items():
        rel = os.path.relpath(dst, install_dir)
        bk = os.path.join(SKY_BACKUP_ROOT, folder, rel)
        tmp = dst + ".tmp"
        try:
            if k in src:
                if not os.path.exists(bk):
                    os.makedirs(os.path.dirname(bk), exist_ok=True)
                    shutil.copy2(dst, bk)
                shutil.copyfile(src[k], tmp)
                os.replace(tmp, dst)  # troca atomica: nunca deixa arquivo pela metade
                res["ok"].append(os.path.basename(dst))
            elif os.path.exists(bk):
                shutil.copy2(bk, dst)
                res["kept"].append(os.path.basename(dst))
        except OSError as e:
            res["errs"].append(f"{rel}: {e}")
            try:
                os.remove(tmp)
            except OSError:
                pass
    return res


# ---- tema / fontes / imagem de loading / splash
BG, SURFACE, SURFACE2 = "#14141b", "#1c1c26", "#262634"
ACCENT, ACCENT_HI, ACCENT_LO = "#7c5cff", "#9279ff", "#6447e0"
TEXT, MUTED, LINE = "#efeef8", "#9a98b3", "#34344a"
UI = {"family": "Segoe UI", "image": None, "image_small": None}
MIN_SPLASH = 2.0  # segundos minimos da tela de loading inicial
IMG_EXTS = (".png", ".gif", ".jpg", ".jpeg", ".webp", ".bmp")


def fnt(size=11):
    return (UI["family"], size)


def res_dir(name):
    """Pasta de recurso: ao lado do script/exe se tiver arquivos; senao a embutida (--add-data)."""
    local = os.path.join(os.path.dirname(sys.executable) if getattr(sys, "frozen", False)
                         else os.path.dirname(os.path.abspath(__file__)), name)
    if os.path.isdir(local) and os.listdir(local):
        return local
    bundle = getattr(sys, "_MEIPASS", None)
    if bundle and os.path.isdir(os.path.join(bundle, name)):
        return os.path.join(bundle, name)
    return local


def ensure_res_dirs():
    """Cria fonts\\ e settings\\ ao lado do script/exe, se ainda nao existirem."""
    base = (os.path.dirname(sys.executable) if getattr(sys, "frozen", False)
            else os.path.dirname(os.path.abspath(__file__)))
    for name in ("fonts", "settings"):
        try:
            os.makedirs(os.path.join(base, name), exist_ok=True)
        except OSError:  # pasta somente leitura: o app abre mesmo assim
            pass


PROFILES_NAME = "Roblox Profiles"
PROF_THUMB = 40  # lado (px) da miniatura na lista de perfis salvos


def profiles_dir():
    """Cria (se preciso) e devolve a pasta 'Roblox Profiles' ao lado do script/exe;
    sem permissao la, usa %APPDATA%\\RobloxClient\\Roblox Profiles."""
    base = (os.path.dirname(sys.executable) if getattr(sys, "frozen", False)
            else os.path.dirname(os.path.abspath(__file__)))
    for top in (base, CFG_DIR):
        path = os.path.join(top, PROFILES_NAME)
        try:
            os.makedirs(path, exist_ok=True)
        except OSError:
            continue
        return path
    raise OSError(f"Nao consegui criar a pasta {PROFILES_NAME}.")


def prof_filename(name):
    return re.sub(r'[\\/:*?"<>|]', "_", str(name)) + ".png"


def save_headshot(uid, path, size="720x720"):
    """Baixa o headshot do usuario como PNG e grava em path. Devolve o tamanho em bytes."""
    th = jget("https://thumbnails.roblox.com/v1/users/avatar-headshot"
              f"?userIds={uid}&size={size}&format=Png&isCircular=false")
    item = (th.get("data") or [{}])[0]
    url = item.get("imageUrl")
    if item.get("state") != "Completed" or not url:
        raise RuntimeError(f"Imagem indisponivel (estado: {item.get('state', '?')}). Tente de novo.")
    data = http(url)
    if data[:8] != b"\x89PNG\r\n\x1a\n":
        raise RuntimeError("O servidor nao devolveu um PNG valido.")
    with open(path, "wb") as f:
        f.write(data)
    return len(data)


def ttf_family(path):
    """Nome da familia (tabela 'name', id 1) de um .ttf/.otf; None se nao der."""
    try:
        with open(path, "rb") as f:
            b = f.read()
        for i in range(struct.unpack_from(">H", b, 4)[0]):
            tag, _c, off, _ln = struct.unpack_from(">4sIII", b, 12 + i * 16)
            if tag == b"name":
                break
        else:
            return None
        _fmt, count, so = struct.unpack_from(">HHH", b, off)
        best = None
        for i in range(count):
            pid, _eid, _lid, nid, ln, o = struct.unpack_from(">6H", b, off + 6 + i * 12)
            if nid != 1:
                continue
            raw = b[off + so + o: off + so + o + ln]
            txt = raw.decode("utf-16-be", "ignore") if pid in (0, 3) else raw.decode("latin-1")
            if txt and (best is None or pid == 3):
                best = txt
        return best
    except (OSError, struct.error, IndexError):
        return None


def load_fonts():
    """Carrega os .ttf/.otf da pasta fonts so para este processo (Windows). Devolve a familia."""
    d = res_dir("fonts")
    if not os.path.isdir(d):
        return None
    found = []
    for n in sorted(os.listdir(d)):
        if not n.lower().endswith((".ttf", ".otf")):
            continue
        p = os.path.join(d, n)
        fam = ttf_family(p)
        if sys.platform.startswith("win"):
            try:
                import ctypes
                if ctypes.windll.gdi32.AddFontResourceExW(p, 0x10, 0) == 0:  # 0x10 = FR_PRIVATE
                    continue
            except (OSError, AttributeError):
                continue
        if fam:
            found.append(fam)
    for fam in found:
        if "fredoka" in fam.lower():
            return fam
    return found[0] if found else None


def find_settings_image():
    d = res_dir("settings")
    if not os.path.isdir(d):
        return None
    files = [n for n in sorted(os.listdir(d)) if n.lower().endswith(IMG_EXTS)]
    for pref in ("loading", "load", "logo", "splash", "icon"):
        for n in files:
            if pref in n.lower():
                return os.path.join(d, n)
    return os.path.join(d, files[0]) if files else None


def load_ui_image(max_w=240, max_h=240):
    """Imagem da pasta settings, reduzida para caber em max_w x max_h. None se nao der."""
    p = find_settings_image()
    return load_photo(p, max_w, max_h) if p else None


def load_photo(p, max_w, max_h):
    """Arquivo de imagem -> PhotoImage reduzida para caber em max_w x max_h (com Pillow aceita
    jpg/webp/bmp tambem; sem, so png/gif). None se nao der."""
    try:
        if HAVE_PIL:
            with Image.open(p) as src:
                im = src.convert("RGBA")
            resample = getattr(Image, "Resampling", Image).LANCZOS
            im.thumbnail((max_w, max_h), resample)  # mantem proporcao, so reduz
            buf = io.BytesIO()
            im.save(buf, "PNG")
            return tk.PhotoImage(data=base64.b64encode(buf.getvalue()))
        img = tk.PhotoImage(file=p)  # sem Pillow: so png/gif
        k = max(-(-img.width() // max_w), -(-img.height() // max_h))  # divisao para cima
        return img.subsample(k) if k > 1 else img
    except Exception:  # noqa: BLE001 - imagem ruim nao pode impedir o app de abrir
        return None


def apply_theme(root):
    fam = UI["family"]
    for name in ("TkDefaultFont", "TkTextFont", "TkMenuFont", "TkHeadingFont", "TkCaptionFont"):
        try:
            tkfont.nametofont(name).configure(family=fam, size=11)
        except tk.TclError:
            pass
    tkfont.Font(root, name="UIText", family=fam, size=11)  # nome sem espacos p/ option_add
    root.configure(bg=BG)
    for opt, val in (("*Listbox.background", SURFACE2), ("*Listbox.foreground", TEXT),
                     ("*Listbox.selectBackground", ACCENT), ("*Listbox.selectForeground", "#ffffff"),
                     ("*Listbox.highlightThickness", 0), ("*Listbox.borderWidth", 0),
                     ("*Listbox.font", "UIText"),
                     ("*Text.background", SURFACE2), ("*Text.foreground", TEXT),
                     ("*Text.insertBackground", TEXT), ("*Text.borderWidth", 0),
                     ("*Text.highlightThickness", 0), ("*Text.padX", 8), ("*Text.padY", 6),
                     ("*Text.font", "UIText"),
                     ("*TCombobox*Listbox.background", SURFACE2), ("*TCombobox*Listbox.foreground", TEXT),
                     ("*TCombobox*Listbox.selectBackground", ACCENT),
                     ("*TCombobox*Listbox.selectForeground", "#ffffff"),
                     ("*TCombobox*Listbox.font", "UIText")):
        root.option_add(opt, val)

    st = ttk.Style(root)
    st.theme_use("clam")
    st.configure(".", background=BG, foreground=TEXT, font=fnt(11), fieldbackground=SURFACE2,
                 bordercolor=LINE, lightcolor=BG, darkcolor=BG, troughcolor=SURFACE2,
                 focuscolor=BG, insertcolor=TEXT)
    st.configure("TFrame", background=BG)
    st.configure("TLabel", background=BG, foreground=TEXT)
    st.configure("Status.TLabel", background=BG, foreground=MUTED, font=fnt(10))
    st.configure("TLabelframe", background=BG, bordercolor=LINE, lightcolor=BG, darkcolor=BG)
    st.configure("TLabelframe.Label", background=BG, foreground=ACCENT_HI, font=fnt(11))
    st.configure("Vertical.TScrollbar", background=SURFACE2, troughcolor=BG, bordercolor=BG,
                 arrowcolor=MUTED, lightcolor=SURFACE2, darkcolor=SURFACE2)
    st.configure("TEntry", fieldbackground=SURFACE2, foreground=TEXT, insertcolor=TEXT,
                 bordercolor=LINE, lightcolor=SURFACE2, darkcolor=SURFACE2, padding=6)
    st.map("TEntry", bordercolor=[("focus", ACCENT)])
    st.configure("TCombobox", fieldbackground=SURFACE2, background=SURFACE2, foreground=TEXT,
                 arrowcolor=TEXT, bordercolor=LINE, lightcolor=SURFACE2, darkcolor=SURFACE2, padding=5)
    st.map("TCombobox", fieldbackground=[("readonly", SURFACE2)], foreground=[("readonly", TEXT)],
           selectbackground=[("readonly", SURFACE2)], selectforeground=[("readonly", TEXT)],
           bordercolor=[("focus", ACCENT)])
    for style in ("TCheckbutton", "TRadiobutton"):
        st.configure(style, background=BG, foreground=TEXT, focuscolor=BG, indicatorcolor=SURFACE2,
                     indicatorbackground=SURFACE2)
        st.map(style, background=[("active", BG)], foreground=[("active", TEXT)],
               indicatorcolor=[("selected", ACCENT), ("pressed", ACCENT_LO)])
    st.configure("Treeview", background=SURFACE2, fieldbackground=SURFACE2, foreground=TEXT,
                 rowheight=30, borderwidth=0, relief="flat", font=fnt(11))
    st.map("Treeview", background=[("selected", ACCENT)], foreground=[("selected", "#ffffff")])
    st.configure("Treeview.Heading", background=SURFACE, foreground=MUTED, relief="flat",
                 padding=(8, 7), font=fnt(10), bordercolor=SURFACE)
    st.map("Treeview.Heading", background=[("active", SURFACE2)])
    st.configure("Horizontal.TScale", background=ACCENT, troughcolor=SURFACE2, bordercolor=BG,
                 lightcolor=ACCENT, darkcolor=ACCENT)
    st.configure("Horizontal.TProgressbar", troughcolor=SURFACE2, background=ACCENT,
                 bordercolor=SURFACE2, lightcolor=ACCENT, darkcolor=ACCENT, thickness=10)


def round_rect(cv, x1, y1, x2, y2, r, **kw):
    """Retangulo arredondado em um Canvas (poligono suavizado)."""
    r = max(0, min(r, (x2 - x1) / 2, (y2 - y1) / 2))
    pts = (x1 + r, y1, x1 + r, y1, x2 - r, y1, x2 - r, y1, x2, y1, x2, y1 + r, x2, y1 + r,
           x2, y2 - r, x2, y2 - r, x2, y2, x2 - r, y2, x2 - r, y2, x1 + r, y2, x1 + r, y2,
           x1, y2, x1, y2 - r, x1, y2 - r, x1, y1 + r, x1, y1 + r, x1, y1)
    return cv.create_polygon(pts, smooth=True, **kw)


# estilo -> (fundo, fundo com mouse, fundo clicado, texto, cor atras do botao)
BTN_STYLES = {
    "primary": (ACCENT, ACCENT_HI, ACCENT_LO, "#ffffff", BG),
    "ghost": (SURFACE2, LINE, SURFACE, TEXT, BG),
    "nav": (SURFACE, SURFACE2, LINE, MUTED, SURFACE),
    "navsel": (ACCENT, ACCENT_HI, ACCENT_LO, "#ffffff", SURFACE),
    "card": (ACCENT, ACCENT_HI, ACCENT_LO, "#ffffff", SURFACE),
}


class RButton(tk.Canvas):
    """Botao arredondado; funciona com mouse e teclado (Tab + Enter/Espaco)."""

    def __init__(self, master, text, command, kind="primary", size=11, anchor="center", pady=8):
        self.btn_font = tkfont.Font(family=UI["family"], size=size)
        self.btn_text, self.btn_cmd, self.btn_kind, self.btn_anchor = text, command, kind, anchor
        self.btn_over = self.btn_down = self.btn_focus = False
        super().__init__(master, width=self.btn_font.measure(text) + 34,
                         height=self.btn_font.metrics("linespace") + pady * 2,
                         bg=BTN_STYLES[kind][4], highlightthickness=0, bd=0,
                         cursor="hand2", takefocus=1)
        for seq, fn in (("<Configure>", lambda _e: self.paint()),
                        ("<Enter>", lambda _e: self.state_set(over=True)),
                        ("<Leave>", lambda _e: self.state_set(over=False, down=False)),
                        ("<ButtonPress-1>", lambda _e: self.state_set(down=True)),
                        ("<ButtonRelease-1>", self.released),
                        ("<FocusIn>", lambda _e: self.state_set(focus=True)),
                        ("<FocusOut>", lambda _e: self.state_set(focus=False)),
                        ("<Return>", lambda _e: self.btn_cmd()),
                        ("<space>", lambda _e: self.btn_cmd())):
            self.bind(seq, fn)

    def state_set(self, over=None, down=None, focus=None):
        if over is not None:
            self.btn_over = over
        if down is not None:
            self.btn_down = down
        if focus is not None:
            self.btn_focus = focus
        self.paint()

    def released(self, _e):
        fire = self.btn_down and self.btn_over
        self.state_set(down=False)  # repinta antes: o comando pode abrir um dialogo
        if fire:
            self.btn_cmd()

    def set_kind(self, kind):
        self.btn_kind = kind
        self.paint()

    def paint(self):
        w, h = self.winfo_width(), self.winfo_height()
        if w <= 1:  # ainda nao desenhado na tela
            w, h = int(self["width"]), int(self["height"])
        base, over, down, fg, _behind = BTN_STYLES[self.btn_kind]
        fill = down if self.btn_down else over if self.btn_over else base
        self.delete("all")
        round_rect(self, 1, 1, w - 1, h - 1, 14, fill=fill,
                   outline=TEXT if self.btn_focus else fill)
        left = self.btn_anchor == "w"
        self.create_text(18 if left else w / 2, h / 2, text=self.btn_text, fill=fg,
                         font=self.btn_font, anchor="w" if left else "center")


def draw_art(cv, image, x, y, r):
    """Imagem da pasta settings centrada em (x, y); sem imagem, um circulo com 'RC'."""
    if image:
        cv.create_image(x, y, image=image, tags="art")
    else:
        cv.create_oval(x - r, y - r, x + r, y + r, fill=ACCENT, outline=ACCENT_HI, width=3, tags="art")
        cv.create_text(x, y, text="RC", fill="#ffffff", font=fnt(int(r * 0.5)), tags="art")


class Loader(tk.Canvas):
    """Loading das operacoes de rede: imagem flutuando e tres pontos pulsando."""

    def __init__(self, master):
        super().__init__(master, bg=BG, highlightthickness=0, bd=0)
        self.msg, self.tick, self.job = "Carregando...", 0, None

    def start(self, text):
        self.stop()
        self.msg, self.tick = text, 0
        self.step()

    def stop(self):
        if self.job:
            self.after_cancel(self.job)
            self.job = None

    def step(self):
        self.tick += 1
        cx, cy = self.winfo_width() / 2, self.winfo_height() / 2
        self.delete("all")
        draw_art(self, UI["image_small"], cx, cy - 60 + 7 * math.sin(self.tick / 7), 60)
        self.create_text(cx, cy + 55, text=self.msg, fill=TEXT, font=fnt(18))
        for i in range(3):
            r = 5 + 3 * max(0.0, math.sin(self.tick / 4 - i))
            x = cx + (i - 1) * 26
            self.create_oval(x - r, cy + 96 - r, x + r, cy + 96 + r, fill=ACCENT_HI, outline="")
        self.job = self.after(33, self.step)


class Pages(ttk.Frame):
    """Substitui o Notebook: botoes na barra lateral, paginas empilhadas no mesmo lugar."""

    def __init__(self, master, sidebar, title_var):
        super().__init__(master)
        self.columnconfigure(0, weight=1)
        self.rowconfigure(0, weight=1)
        self.sidebar, self.title_var, self.items = sidebar, title_var, []
        self.on_show = []

    def add(self, frame, text):
        frame.grid(row=0, column=0, sticky="nsew")
        btn = RButton(self.sidebar, text, lambda: self.show(frame), kind="nav", size=13,
                      anchor="w", pady=11)
        btn.pack(fill="x", padx=12, pady=3)
        self.items.append((frame, btn, text))
        if len(self.items) == 1:
            self.show(frame)

    def show(self, frame):
        frame.tkraise()
        for f, b, t in self.items:
            b.set_kind("navsel" if f is frame else "nav")
            if f is frame:
                self.title_var.set(t)
        for fn in self.on_show:
            fn(frame)


class Splash:
    """Tela de loading inicial, em paisagem e sem borda: imagem a esquerda, progresso a direita."""

    W, H = 720, 360

    def __init__(self, root):
        self.top = tk.Toplevel(root)
        self.top.overrideredirect(True)
        x = max(0, (self.top.winfo_screenwidth() - self.W) // 2)
        y = max(0, (self.top.winfo_screenheight() - self.H) // 2)
        self.top.geometry(f"{self.W}x{self.H}+{x}+{y}")
        cv = tk.Canvas(self.top, width=self.W, height=self.H, bg=BG, highlightthickness=0, bd=0)
        cv.pack()
        self.cv = cv
        cv.create_rectangle(1, 1, self.W - 2, self.H - 2, outline=ACCENT, width=2)
        round_rect(cv, 24, 24, 324, 336, 28, fill=SURFACE, outline=SURFACE)
        draw_art(cv, UI["image"], 174, 180, 80)
        cv.create_text(362, 118, text="Roblox Client", anchor="w", fill=TEXT, font=fnt(30))
        self.txt = cv.create_text(362, 176, text="Iniciando...", anchor="w", fill=MUTED, font=fnt(12))
        round_rect(cv, 362, 220, 680, 238, 9, fill=SURFACE2, outline=SURFACE2)
        self.pct_txt = cv.create_text(680, 262, text="0%", anchor="e", fill=ACCENT_HI, font=fnt(12))
        self.shown, self.target = 0.0, 0.0
        try:
            self.top.attributes("-topmost", True)
        except tk.TclError:
            pass
        self.top.update()

    def set(self, pct, text):
        self.target = float(pct)
        self.cv.itemconfigure(self.txt, text=text)
        self.pump()

    def pump(self):
        """Um quadro: a barra anda suavemente ate o valor pedido."""
        self.shown += (self.target - self.shown) * 0.12
        if self.target - self.shown < 0.5:
            self.shown = self.target
        self.cv.delete("bar")
        if self.shown > 0:
            end = 362 + max(18.0, 318 * self.shown / 100)
            round_rect(self.cv, 362, 220, end, 238, 9, fill=ACCENT, outline=ACCENT, tags="bar")
        self.cv.itemconfigure(self.pct_txt, text=f"{int(self.shown)}%")
        self.top.update()

    def close(self):
        self.top.destroy()


# ---- navegador embutido (roda em processo separado: pywebview + WebView2, so Windows)
AD_DOMAINS = (
    "doubleclick.net", "googlesyndication.com", "googleadservices.com", "adservice.google.com",
    "googletagservices.com", "googletagmanager.com", "google-analytics.com", "amazon-adsystem.com",
    "adnxs.com", "adsrvr.org", "pubmatic.com", "rubiconproject.com", "openx.net", "criteo.com",
    "criteo.net", "taboola.com", "outbrain.com", "mgid.com", "revcontent.com", "popads.net",
    "popcash.net", "propellerads.com", "adsterra.com", "onclickads.net", "exoclick.com",
    "media.net", "casalemedia.com", "smartadserver.com", "33across.com", "sharethrough.com",
    "ezoic.net", "ezojs.com", "mediavine.com", "adthrive.com", "pub.network", "a-ads.com",
)
# roda antes dos scripts de cada pagina: esconde espacos de anuncio e bloqueia pop-ups
AD_SCRIPT = """
(() => {
  window.open = () => null;
  const css = 'ins.adsbygoogle,[id^="google_ads"],[id^="div-gpt-ad"],[id^="ezoic-pub-ad"],' +
    'iframe[src*="doubleclick.net"],iframe[src*="googlesyndication.com"]{display:none!important}';
  const add = () => {
    const st = document.createElement('style');
    st.textContent = css;
    (document.head || document.documentElement).appendChild(st);
  };
  if (document.documentElement) add();
  else document.addEventListener('DOMContentLoaded', add);
})();
"""
WEB_LOG = os.path.join(CFG_DIR, "webview.log")


def is_ad_url(url):
    """True se o host da URL e um dominio da lista (ou subdominio dele)."""
    try:
        host = (urllib.parse.urlsplit(url).hostname or "").lower()
    except ValueError:
        return False
    return any(host == d or host.endswith("." + d) for d in AD_DOMAINS)


def run_webview(parent_hwnd, adblock=True, block_downloads=True):
    """Processo filho: abre o site e encaixa a janela dentro do frame 'parent_hwnd' do app.
    adblock: filtro de dominios + script anti-popup; block_downloads: cancela downloads."""
    import ctypes
    from ctypes import wintypes

    import webview  # type: ignore[import-not-found]

    u32 = ctypes.windll.user32
    u32.SetParent.argtypes = [wintypes.HWND, wintypes.HWND]
    u32.SetWindowLongW.argtypes = [wintypes.HWND, ctypes.c_int, ctypes.c_long]
    u32.MoveWindow.argtypes = [wintypes.HWND, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                               ctypes.c_int, wintypes.BOOL]
    u32.GetClientRect.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.RECT)]
    u32.IsWindow.argtypes = [wintypes.HWND]

    webview.settings["ALLOW_DOWNLOADS"] = not block_downloads  # True: o pywebview abre "Salvar como"
    webview.settings["OPEN_EXTERNAL_LINKS_IN_BROWSER"] = False  # pop-up nao abre no seu navegador
    window = webview.create_window("RobloxClientWeb", html="<body style='background:#14141b'></body>",
                                   frameless=True, easy_drag=False, width=800, height=500)
    keep = []  # mantem vivos os handlers .NET

    def setup():
        if not window.events.loaded.wait(30):
            raise RuntimeError("O WebView2 nao iniciou em 30 s.")
        from System import Action  # type: ignore[import-not-found]

        errors = []

        def on_ui():  # chamadas do WebView2 precisam rodar na thread da interface
            try:
                core = window.native.webview.CoreWebView2
                if adblock:
                    from Microsoft.Web.WebView2.Core import (  # type: ignore[import-not-found]
                        CoreWebView2WebResourceContext)

                    def on_request(_sender, args):
                        if is_ad_url(str(args.Request.Uri)):
                            args.Response = core.Environment.CreateWebResourceResponse(
                                None, 403, "Blocked", "")

                    keep.append(on_request)
                    core.AddWebResourceRequestedFilter("*", CoreWebView2WebResourceContext.All)
                    core.WebResourceRequested += on_request
                    core.AddScriptToExecuteOnDocumentCreatedAsync(AD_SCRIPT)
                hwnd = window.native.Handle.ToInt64()
                u32.SetWindowLongW(hwnd, -16, 0x40000000 | 0x10000000)  # WS_CHILD | WS_VISIBLE
                u32.SetParent(hwnd, parent_hwnd)
                keep.append(hwnd)
            except Exception as e:  # noqa: BLE001
                errors.append(e)

        window.native.Invoke(Action(on_ui))
        if errors:  # sem bloqueio ou sem encaixe: fecha, e o app mostra o erro
            window.destroy()
            raise errors[0]
        hwnd = keep[-1]
        window.load_url(EXPLOIT_URL)  # so carrega depois do bloqueador estar ligado
        last = None
        while u32.IsWindow(parent_hwnd):  # acompanha o tamanho do frame do app
            rc_ = wintypes.RECT()
            u32.GetClientRect(parent_hwnd, ctypes.byref(rc_))
            size = (rc_.right, rc_.bottom)
            if size != last:
                u32.MoveWindow(hwnd, 0, 0, size[0], size[1], True)
                last = size
            time.sleep(0.2)
        window.destroy()

    def guarded():
        try:
            setup()
        except Exception:  # noqa: BLE001 - registra e sai com erro
            traceback.print_exc()
            sys.stderr.flush()
            os._exit(1)

    webview.start(guarded, gui="edgechromium")


def webview_command(hwnd, adblock=True, block_downloads=True):
    me = [sys.executable] if getattr(sys, "frozen", False) else [sys.executable, os.path.abspath(__file__)]
    return me + ["--webview", str(hwnd), "1" if adblock else "0", "1" if block_downloads else "0"]


class App:
    def __init__(self, root, progress=None):
        self.root = root
        prog = progress or (lambda pct, txt: None)
        prog(35, "Lendo configuracao...")
        self.cfg = load_cfg()
        self.avatar_img = None
        self.profile_uid = None   # usuario exibido na aba Perfil (para Salvar imagem)
        self.profile_name = None
        try:
            self.prof_dir = profiles_dir()   # cria a pasta "Roblox Profiles" sozinho
        except OSError:
            self.prof_dir = None
        self.prof_items = [dict(x) for x in self.cfg["pinned_profiles"]]  # so os fixados voltam ao abrir
        self.prof_thumbs = {}
        root.title("Roblox Client")
        sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
        w, h = min(1200, sw - 40), min(680, sh - 80)
        h = min(h, int(w * 0.62))  # sempre mais larga que alta
        root.geometry(f"{w}x{h}+{max(0, (sw - w) // 2)}+{max(0, (sh - h) // 2 - 20)}")
        root.minsize(min(1100, w), min(620, h))
        root.configure(bg=BG)
        root.columnconfigure(1, weight=1)
        root.rowconfigure(0, weight=1)

        prog(45, "Montando a interface...")
        side = tk.Frame(root, bg=SURFACE, width=220)
        side.grid(row=0, column=0, rowspan=2, sticky="ns")
        side.pack_propagate(False)
        tk.Label(side, text="Roblox\nClient", font=fnt(24), fg=TEXT, bg=SURFACE, justify="left",
                 anchor="w").pack(fill="x", padx=20, pady=(26, 20))
        tk.Label(side, text=f"v{APP_VERSION}", font=fnt(10), fg=MUTED, bg=SURFACE, anchor="w").pack(
            side="bottom", fill="x", padx=20, pady=14)

        main = ttk.Frame(root)
        main.grid(row=0, column=1, sticky="nsew", padx=20, pady=(16, 0))
        main.columnconfigure(0, weight=1)
        main.rowconfigure(1, weight=1)
        self.title_var = tk.StringVar()
        ttk.Label(main, textvariable=self.title_var, font=fnt(24)).grid(row=0, column=0, sticky="w",
                                                                         pady=(0, 10))
        pages = Pages(main, side, self.title_var)
        pages.grid(row=1, column=0, sticky="nsew")

        self.status = tk.StringVar(value="Pronto.")
        ttk.Label(root, textvariable=self.status, style="Status.TLabel", anchor="w").grid(
            row=1, column=1, sticky="ew", padx=20, pady=(6, 10))

        # overlay de loading (imagem da pasta settings) mostrado durante operacoes de rede
        self.overlay = tk.Frame(main, bg=BG)
        self.loader = Loader(self.overlay)
        self.loader.pack(fill="both", expand=True)

        prog(55, "Perfil e favoritos...")
        self.build_info(pages)
        self.build_profile(pages)
        self.build_favs(pages)
        self.build_games(pages)
        prog(66, "FastFlags...")
        self.build_fflags(pages)
        prog(78, "Textures...")
        self.build_textures(pages)
        self.build_skybox(pages)
        prog(90, "Versoes do Roblox...")
        self.build_install(pages)
        self.build_exploiting(pages)
        # as paginas sao empilhadas: cada frame criado depois fica por cima (ate o ultimo, Exploiting),
        # entao so no fim traz a primeira (Info) para a frente e roda os on_show
        pages.show(pages.items[0][0])
        prog(100, "Pronto!")

    # ---- util
    def loading(self, on, text="Carregando..."):
        if on:
            self.overlay.place(relx=0, rely=0, relwidth=1, relheight=1)
            self.overlay.tkraise()
            self.loader.start(text)
        else:
            self.loader.stop()
            self.overlay.place_forget()

    def bg(self, work, done):
        self.status.set("Carregando...")
        self.loading(True)

        def finish(res, msg):
            self.loading(False)
            if msg is not None:
                self.fail(msg)
            else:
                done(res)

        def runner():
            try:
                res = work()
            except Exception as e:  # noqa: BLE001
                msg = str(e)
                self.root.after(0, lambda: finish(None, msg))
                return
            self.root.after(0, lambda: finish(res, None))

        threading.Thread(target=runner, daemon=True).start()

    def fail(self, msg):
        self.status.set("Erro: " + msg)
        messagebox.showerror(APP, msg)

    # ---- aba Info (primeira da barra lateral, acima de Perfil)
    def build_info(self, nb):
        f = ttk.Frame(nb, padding=10)
        nb.add(f, text="Info")
        py = sys.version_info
        rows = (
            ("Versao", APP_VERSION),
            ("Dono", APP_OWNER),
            ("Linguagem", f"Python {py.major}.{py.minor}.{py.micro} (interface em tkinter)"),
            ("Open source", "Sim"),
        )
        for i, (k, v) in enumerate(rows):
            ttk.Label(f, text=k, foreground=MUTED).grid(row=i, column=0, sticky="w", padx=(0, 28), pady=8)
            ttk.Label(f, text=v, font=fnt(13)).grid(row=i, column=1, sticky="w", pady=8)

    # ---- aba Perfil
    def build_profile(self, nb):
        f = ttk.Frame(nb, padding=10)
        nb.add(f, text="Perfil")
        row = ttk.Frame(f)
        row.pack(fill="x")
        ttk.Label(row, text="Username:").pack(side="left")
        self.user_var = tk.StringVar()
        e = ttk.Entry(row, textvariable=self.user_var)
        e.pack(side="left", fill="x", expand=True, padx=6)
        e.bind("<Return>", lambda _e: self.lookup_user())
        RButton(row, "Buscar", self.lookup_user).pack(side="left")

        body = ttk.Frame(f)
        body.pack(fill="both", expand=True, pady=10)
        left = ttk.Frame(body)
        left.pack(side="left", anchor="n", padx=(0, 10))
        self.avatar_lbl = ttk.Label(left, text="(sem avatar)", width=20, anchor="center")
        self.avatar_lbl.pack(side="top")
        RButton(left, "Salvar imagem", self.save_avatar, kind="ghost").pack(side="top", pady=(8, 0))

        panel = ttk.Frame(body)
        panel.pack(side="right", fill="y", padx=(10, 0))
        ttk.Label(panel, text="Perfis salvos", foreground=MUTED).pack(anchor="w")
        pbtn = ttk.Frame(panel)
        pbtn.pack(side="bottom", fill="x", pady=(8, 0))
        RButton(pbtn, "Fixar / desafixar", self.prof_toggle_pin, kind="ghost").pack(fill="x")
        RButton(pbtn, "Abrir pasta", self.prof_open_folder, kind="ghost").pack(fill="x", pady=(6, 0))
        wrap = ttk.Frame(panel)
        wrap.pack(fill="both", expand=True, pady=(4, 0))
        ttk.Style().configure("Prof.Treeview", rowheight=PROF_THUMB + 8)
        self.prof_tree = ttk.Treeview(wrap, show="tree", selectmode="browse", height=5,
                                      style="Prof.Treeview")
        self.prof_tree.column("#0", width=200, stretch=True)
        psb = ttk.Scrollbar(wrap, orient="vertical", command=self.prof_tree.yview)
        self.prof_tree.configure(yscrollcommand=psb.set)
        psb.pack(side="right", fill="y")
        self.prof_tree.pack(side="left", fill="both", expand=True)
        self.prof_tree.bind("<Double-1>", self.prof_open)
        self.profile_txt = tk.Text(body, height=14, wrap="word", state="disabled")
        self.profile_txt.pack(side="left", fill="both", expand=True)
        self.prof_refresh()

    def lookup_user(self):
        name = self.user_var.get().strip()
        if not name:
            return

        def work():
            r = jget("https://users.roblox.com/v1/usernames/users",
                     {"usernames": [name], "excludeBannedUsers": False})
            if not r.get("data"):
                raise RuntimeError("Usuario nao encontrado.")
            uid = r["data"][0]["id"]
            info = jget(f"https://users.roblox.com/v1/users/{uid}")
            amigos = jget(f"https://friends.roblox.com/v1/users/{uid}/friends/count").get("count", "?")
            seguidores = jget(f"https://friends.roblox.com/v1/users/{uid}/followers/count").get("count", "?")
            seguindo = jget(f"https://friends.roblox.com/v1/users/{uid}/followings/count").get("count", "?")
            img = None
            th = jget("https://thumbnails.roblox.com/v1/users/avatar-headshot"
                      f"?userIds={uid}&size=150x150&format=Png&isCircular=false")
            url = (th.get("data") or [{}])[0].get("imageUrl")
            if url:
                img = http(url)
            saved = False   # grava tambem em "Roblox Profiles"; se falhar, a busca segue normal
            try:
                save_headshot(uid, os.path.join(profiles_dir(), prof_filename(info.get("name"))))
                saved = True
            except (RuntimeError, OSError):
                pass
            return info, amigos, seguidores, seguindo, img, saved

        def done(res):
            info, amigos, seguidores, seguindo, img, saved = res
            lines = [
                f"Username: {info.get('name')}",
                f"Display name: {info.get('displayName')}",
                f"User ID: {info.get('id')}",
                f"Criada em: {info.get('created', '?')}",
                f"Banido: {'sim' if info.get('isBanned') else 'nao'}",
                f"Amigos: {amigos}   Seguidores: {seguidores}   Seguindo: {seguindo}",
                "",
                "Descricao:",
                info.get("description") or "(vazia)",
            ]
            self.profile_txt.config(state="normal")
            self.profile_txt.delete("1.0", "end")
            self.profile_txt.insert("1.0", "\n".join(lines))
            self.profile_txt.config(state="disabled")
            if img:
                self.avatar_img = tk.PhotoImage(data=base64.b64encode(img))
                self.avatar_lbl.config(image=self.avatar_img, text="")
            else:
                self.avatar_img = None
                self.avatar_lbl.config(image="", text="(avatar indisponivel)")
            self.profile_uid, self.profile_name = info.get("id"), info.get("name")
            self.prof_add(info.get("id"), info.get("name"))   # entra na lista "Perfis salvos"
            self.status.set(f"Perfil de {info.get('name')} carregado."
                            + (" Imagem salva em Roblox Profiles." if saved
                               else " (nao consegui salvar a imagem)"))

        self.bg(work, done)

    def save_avatar(self):
        """Salva o headshot (PNG 720x720) do usuario exibido no lugar que voce escolher."""
        uid, name = self.profile_uid, self.profile_name
        if not uid:
            messagebox.showinfo(APP, "Busque um usuario primeiro.")
            return
        path = filedialog.asksaveasfilename(
            parent=self.root, title="Salvar imagem do perfil", defaultextension=".png",
            initialfile=prof_filename(name), filetypes=[("PNG", "*.png")])
        if not path:
            return

        def work():
            return save_headshot(uid, path)

        def done(n):
            self.status.set(f"Imagem salva ({n / 1024:.0f} KB): {path}")

        self.bg(work, done)

    # ---- lista de perfis salvos (direita da aba Perfil)
    def prof_pinned(self, uid):
        return any(x["id"] == uid for x in self.cfg["pinned_profiles"])

    def prof_thumb(self, p):
        uid = p["id"]
        if uid not in self.prof_thumbs:
            im = None
            if self.prof_dir:
                try:
                    im = tk.PhotoImage(file=os.path.join(self.prof_dir, prof_filename(p["name"])))
                    if im.width() > PROF_THUMB:
                        im = im.subsample(max(1, im.width() // PROF_THUMB))
                except (tk.TclError, OSError):
                    im = None
            self.prof_thumbs[uid] = im  # mantem referencia (senao o Tk apaga a imagem)
        return self.prof_thumbs[uid]

    def prof_refresh(self, select=None):
        self.prof_tree.delete(*self.prof_tree.get_children())
        for p in sorted(self.prof_items, key=lambda x: not self.prof_pinned(x["id"])):  # fixados primeiro
            kw = {"text": " " + p["name"] + ("  (fixado)" if self.prof_pinned(p["id"]) else "")}
            img = self.prof_thumb(p)
            if img is not None:
                kw["image"] = img
            self.prof_tree.insert("", "end", iid=str(p["id"]), **kw)
        if select is not None and self.prof_tree.exists(str(select)):
            self.prof_tree.selection_set(str(select))

    def prof_add(self, uid, name):
        self.prof_thumbs.pop(uid, None)  # imagem nova: recarrega a miniatura
        p = next((x for x in self.prof_items if x["id"] == uid), None)
        if p:
            p["name"] = name
        else:
            self.prof_items.append({"id": uid, "name": name})
        pin = next((x for x in self.cfg["pinned_profiles"] if x["id"] == uid), None)
        if pin and pin["name"] != name:
            pin["name"] = name
            save_cfg(self.cfg)
        self.prof_refresh(select=uid)

    def prof_toggle_pin(self):
        s = self.prof_tree.selection()
        p = next((x for x in self.prof_items if str(x["id"]) == s[0]), None) if s else None
        if p is None:
            messagebox.showinfo(APP, "Selecione um perfil da lista.")
            return
        pins = self.cfg["pinned_profiles"]
        if self.prof_pinned(p["id"]):
            pins[:] = [x for x in pins if x["id"] != p["id"]]
            self.status.set(f"{p['name']} desafixado (nao volta sozinho ao abrir o app).")
        else:
            pins.append({"id": p["id"], "name": p["name"]})
            self.status.set(f"{p['name']} fixado (aparece sempre ao abrir o app).")
        save_cfg(self.cfg)
        self.prof_refresh(select=p["id"])

    def prof_open(self, event):
        row = self.prof_tree.identify_row(event.y)
        p = next((x for x in self.prof_items if str(x["id"]) == row), None) if row else None
        if p:
            self.user_var.set(p["name"])
            self.lookup_user()

    def prof_open_folder(self):
        path = self.prof_dir
        if not path or not os.path.isdir(path):
            messagebox.showinfo(APP, "A pasta Roblox Profiles ainda nao existe.")
        elif sys.platform.startswith("win"):
            os.startfile(path)  # type: ignore[attr-defined]
        else:
            messagebox.showinfo(APP, path)

    # ---- aba Favoritos
    def build_favs(self, nb):
        f = ttk.Frame(nb, padding=10)
        nb.add(f, text="Favoritos")
        add = ttk.Frame(f)
        add.pack(fill="x", pady=(0, 8))
        ttk.Label(add, text="Place ID:").pack(side="left")
        self.fav_id = tk.StringVar()
        e = ttk.Entry(add, textvariable=self.fav_id, width=16)
        e.pack(side="left", padx=6)
        e.bind("<Return>", lambda _e: self.fav_add())
        ttk.Label(add, text="Nome (opcional):").pack(side="left")
        self.fav_name = tk.StringVar()
        ttk.Entry(add, textvariable=self.fav_name).pack(side="left", fill="x", expand=True, padx=6)
        RButton(add, "Adicionar", self.fav_add).pack(side="left")
        self.fav_list = tk.Listbox(f, activestyle="dotbox")
        self.fav_list.pack(fill="both", expand=True)
        self.fav_list.bind("<Double-1>", lambda _e: self.fav_join())
        row = ttk.Frame(f)
        row.pack(fill="x", pady=(8, 0))
        RButton(row, "Entrar", self.fav_join).pack(side="left")
        RButton(row, "Remover", self.fav_remove, kind="ghost").pack(side="left", padx=6)
        self.refresh_favs()

    def fav_add(self):
        v = self.fav_id.get().strip()
        if not v.isdigit():
            messagebox.showwarning(APP, "Place ID deve ser numerico.")
            return
        pid = int(v)
        if any(x["placeId"] == pid for x in self.cfg["favorites"]):
            self.status.set("Ja esta nos favoritos.")
            return
        name = self.fav_name.get().strip()
        if name:
            self.fav_store(pid, name)
            return

        def work():  # sem nome: tenta buscar o nome do jogo; se falhar usa "Place <id>"
            try:
                uni = jget(f"https://apis.roblox.com/universes/v1/places/{pid}/universe").get("universeId")
                return jget(f"https://games.roblox.com/v1/games?universeIds={uni}")["data"][0]["name"]
            except Exception:  # noqa: BLE001
                return None

        self.bg(work, lambda n: self.fav_store(pid, n or f"Place {pid}"))

    def fav_store(self, pid, name):
        self.cfg["favorites"].append({"placeId": pid, "name": name})
        save_cfg(self.cfg)
        self.refresh_favs()
        self.fav_id.set("")
        self.fav_name.set("")
        self.status.set(f"Favorito adicionado: {name}")

    def refresh_favs(self):
        self.fav_list.delete(0, "end")
        for x in self.cfg["favorites"]:
            self.fav_list.insert("end", f"{x['name']}  [{x['placeId']}]")

    def fav_sel(self):
        s = self.fav_list.curselection()
        return self.cfg["favorites"][s[0]] if s else None

    def fav_join(self):
        x = self.fav_sel()
        if x:
            self.go(x["placeId"])

    def fav_remove(self):
        x = self.fav_sel()
        if x:
            self.cfg["favorites"].remove(x)
            save_cfg(self.cfg)
            self.refresh_favs()


    # ---- aba Games
    CARD_W, CARD_H = 184, 270

    def build_games(self, nb):
        f = ttk.Frame(nb, padding=10)
        nb.add(f, text="Games")
        self.games = []                        # todos os jogos da lista atual (so dados)
        self.cards = {}                        # indice -> (card, id no canvas): so os visiveis
        self.icon_cache = collections.OrderedDict()
        self.icon_pending, self.icon_failed, self.icon_wanted = set(), set(), set()
        self.icon_pool = concurrent.futures.ThreadPoolExecutor(max_workers=4)
        self.cols, self.reveal, self.render_job, self.region = 0, None, None, None
        self.popular_cache: "list | None" = None
        self.games_loaded, self.games_busy = False, False
        self.games_gen = 0  # muda a cada nova lista; carregamentos antigos sao descartados
        self.detail_view = None
        self.games_page = f
        row = ttk.Frame(f)
        row.pack(fill="x")
        self.game_query = tk.StringVar()
        e = ttk.Entry(row, textvariable=self.game_query)
        e.pack(side="left", fill="x", expand=True, padx=(0, 6))
        e.bind("<Return>", lambda _e: self.games_search())
        RButton(row, "Pesquisar", self.games_search).pack(side="left")
        RButton(row, "Populares", self.games_popular, kind="ghost").pack(side="left", padx=(6, 0))
        self.games_title = tk.StringVar(value="Jogos mais jogados agora")
        ttk.Label(f, textvariable=self.games_title, font=fnt(15)).pack(anchor="w", pady=(10, 6))

        area = ttk.Frame(f)
        area.pack(fill="both", expand=True)
        self.games_cv = tk.Canvas(area, bg=BG, highlightthickness=0, bd=0, yscrollincrement=30)
        bar = ttk.Scrollbar(area, orient="vertical", command=self.games_cv.yview)

        seen_view: list = [None]

        def moved(first, last):  # chamado pelo Tk quando a rolagem pode ter mudado
            bar.set(first, last)
            if (first, last) != seen_view[0]:
                seen_view[0] = (first, last)
                self.games_schedule()

        self.games_cv.configure(yscrollcommand=moved)
        bar.pack(side="right", fill="y")
        self.games_cv.pack(side="left", fill="both", expand=True)
        self.games_cv.bind("<Configure>", lambda _e: self.games_schedule())
        # roda do mouse so enquanto o ponteiro esta sobre a lista
        area.bind("<Enter>", lambda _e: self.games_wheel(True))
        area.bind("<Leave>", lambda _e: self.games_wheel(False))
        # populares so sao baixados quando a aba e aberta pela primeira vez

        def shown(page):  # trocar de aba (ou clicar em Games de novo) volta para a lista
            self.game_close()
            if page is f:
                self.games_first_show()

        nb.on_show.append(shown)

    def games_wheel(self, on):
        for seq in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
            if on:
                self.root.bind_all(seq, self.games_scroll)
            else:
                self.root.unbind_all(seq)

    def games_scroll(self, event):
        up = event.num == 4 or event.delta > 0
        top, bottom = self.games_cv.yview()
        if (up and top > 0) or (not up and bottom < 1):
            self.games_cv.yview_scroll(-3 if up else 3, "units")

    def games_first_show(self):
        if not self.games_loaded:
            self.games_popular()

    def games_popular(self):
        if self.games_busy:
            return
        self.game_query.set("")
        title = "Jogos mais famosos agora"
        if self.popular_cache:  # lista ja baixada por completo
            self.games_gen += 1
            self.games_reset(title, list(self.popular_cache))
            self.status.set(f"{len(self.games)} jogo(s) carregados.")
            return
        session = uuid.uuid4()
        self.games_fetch(title, lambda c: popular_page(session, c), ("sort", 0), cache=True)

    def games_search(self):
        q = self.game_query.get().strip()
        if not q:
            self.games_popular()
            return
        session = uuid.uuid4()
        self.games_fetch(f"Resultados para \u201c{q}\u201d", lambda c: search_page(q, session, c), "")

    def games_fetch(self, title, fetch, start, cache=False):
        """1a pagina + imagem do 1o jogo com loading; as demais paginas em segundo plano."""
        if self.games_busy:
            return
        self.games_busy = True
        self.games_gen += 1  # cancela o carregamento anterior ja
        gen = self.games_gen

        def work():
            try:
                items, cursor = fetch(start)
                seen = set()
                games = attach_icons(parse_games(items, seen))
                first = download_icon(games[0]["icon"]) if games else None
                return games, first, cursor, seen, None
            except Exception as e:  # noqa: BLE001 - tratado em done para liberar games_busy
                return [], None, None, set(), str(e)

        def done(res):
            self.games_busy = False
            games, first, cursor, seen, error = res
            if error:
                self.fail(error)
                return
            self.games_loaded = True
            if first:
                self.icon_store(games[0]["universeId"], first)
            self.games_reset(title, games)
            self.games_load_rest(gen, title, fetch, cursor, seen, cache)

        self.bg(work, done)

    def games_load_rest(self, gen, title, fetch, cursor, seen, cache):
        def cancelled():
            return gen != self.games_gen

        def post(fn):
            self.root.after(0, lambda: None if cancelled() else fn())

        guard = UsageGuard()

        def pause():
            def show(ram, cpu):
                def ui():
                    self.icon_trim(ICON_CACHE_MAX // 4)
                    gc.collect()
                    self.status.set(f"Pausado para aliviar o PC - RAM {ram:.1f}% | CPU {cpu:.1f}% "
                                    f"({len(self.games)} jogos)")
                post(ui)

            guard.wait(cancelled, show)

        def runner():
            error = load_pages(fetch, cursor, seen, lambda new: post(lambda: self.games_append(new)),
                               cancelled, pause)
            post(lambda: self.games_finish(title, error, cache))

        threading.Thread(target=runner, daemon=True).start()

    def games_append(self, new):
        self.games.extend(new)
        self.status.set(f"Carregando jogos... {len(self.games)}")
        self.games_schedule()

    def games_finish(self, title, error, cache):
        if not self.games:
            self.games_title.set(title + " - nada encontrado")
        if error:
            self.status.set(f"Parou em {len(self.games)} jogos: {error}")
            return
        if cache and self.games:
            self.popular_cache = list(self.games)
        self.status.set(f"{len(self.games)} jogo(s): a API nao retornou mais.")

    def games_reset(self, title, games):
        self.cards_clear()
        self.games = games
        self.icon_failed.clear()
        self.games_title.set(title)
        self.games_cv.yview_moveto(0)
        self.reveal = 1  # comeca com um card; os outros da tela entram em seguida
        self.games_render()
        gen = self.games_gen
        self.root.after(70, lambda: self.games_reveal_step(gen))

    def games_reveal_step(self, gen):
        if gen != self.games_gen or self.reveal is None:
            return
        self.reveal += 1
        if self.reveal >= 24:
            self.reveal = None  # primeira tela completa: sem mais atraso
        else:
            self.root.after(70, lambda: self.games_reveal_step(gen))
        self.games_render()

    # ---- lista virtual: so existem widgets para as linhas visiveis
    def games_schedule(self):
        if self.render_job is None:
            self.render_job = self.root.after_idle(self.games_render)

    def card_drop(self, index):
        card, item = self.cards.pop(index)
        self.games_cv.delete(item)
        card.destroy()

    def cards_clear(self):
        for index in list(self.cards):
            self.card_drop(index)
        self.icon_wanted = set()

    def games_render(self):
        self.render_job = None
        cv = self.games_cv
        width, height = max(cv.winfo_width(), self.CARD_W), max(cv.winfo_height(), self.CARD_H)
        cols = max(1, width // self.CARD_W)
        if cols != self.cols:
            self.cards_clear()
            self.cols = cols
        total = len(self.games)
        rows = -(-total // cols)
        region = (0, 0, width, max(height, rows * self.CARD_H))
        if region != self.region:  # reconfigurar sem mudanca faria o Tk redesenhar em loop
            self.region = region
            cv.configure(scrollregion=region)
        top = cv.canvasy(0)
        first = max(0, int(top // self.CARD_H) - 1) * cols
        last = min(total, (int((top + height) // self.CARD_H) + 2) * cols)
        if self.reveal is not None:
            last = min(last, self.reveal)
        for index in [i for i in self.cards if not first <= i < last]:
            self.card_drop(index)
        self.icon_wanted = {self.games[i]["universeId"] for i in range(first, last)}
        for index in range(first, last):
            if index not in self.cards:
                g = self.games[index]
                png = self.icon_cache.get(g["universeId"])
                card = self.game_card(g, png)
                item = cv.create_window((index % cols) * self.CARD_W + 6,
                                        (index // cols) * self.CARD_H + 6, window=card, anchor="nw")
                self.cards[index] = (card, item)
                if png is None:
                    self.icon_request(g)

    # ---- icones sob demanda
    def icon_store(self, uni, png):
        self.icon_cache[uni] = png
        self.icon_cache.move_to_end(uni)
        self.icon_trim(ICON_CACHE_MAX)

    def icon_trim(self, keep):
        while len(self.icon_cache) > keep:
            self.icon_cache.popitem(last=False)

    def icon_request(self, g):
        uni, url = g["universeId"], g.get("icon")
        if not url or uni in self.icon_pending or uni in self.icon_failed:
            return
        self.icon_pending.add(uni)

        def job():
            wanted = uni in self.icon_wanted  # saiu da tela enquanto esperava na fila: nao baixa
            png = download_icon(url) if wanted else None
            self.root.after(0, lambda: self.icon_ready(uni, png, wanted))

        self.icon_pool.submit(job)

    def icon_ready(self, uni, png, tried):
        self.icon_pending.discard(uni)
        if png:
            self.icon_store(uni, png)
        elif tried:
            self.icon_failed.add(uni)
        for index, (card, _item) in list(self.cards.items()):
            if self.games[index]["universeId"] == uni:
                if png:
                    self.card_set_image(card, png)
                elif not tried:  # voltou para a tela depois de ser pulado
                    self.icon_request(self.games[index])

    def card_set_image(self, card, png):
        try:
            img = tk.PhotoImage(data=base64.b64encode(png))
        except tk.TclError:
            return
        pic = getattr(card, "pic")
        pic.config(image=img, text="", width=150, height=150)
        setattr(card, "image", img)  # a imagem vive so enquanto o card existir

    def game_card(self, g, png):
        card = tk.Frame(self.games_cv, bg=SURFACE, width=self.CARD_W - 12, height=self.CARD_H - 12)
        card.pack_propagate(False)
        pic = tk.Label(card, text="(carregando imagem)\nclique p/ detalhes", bg=SURFACE2, fg=MUTED,
                       width=18, height=7, cursor="hand2")
        setattr(card, "pic", pic)
        if png:
            self.card_set_image(card, png)
        pic.pack(pady=(8, 4))
        pic.bind("<Button-1>", lambda _e: self.game_open(g))
        name = g["name"] if len(g["name"]) <= 20 else g["name"][:18] + "..."
        tk.Label(card, text=name, bg=SURFACE, fg=TEXT, font=fnt(11)).pack()
        tk.Label(card, text=f"ID {g['placeId']}", bg=SURFACE, fg=MUTED, font=fnt(9)).pack()
        RButton(card, "Jogar", lambda: self.go(g["placeId"]), kind="card", pady=4).pack(
            side="bottom", pady=8)
        return card

    def game_open(self, g):
        if self.games_busy:
            return
        self.games_busy = True

        def done(d):
            self.games_busy = False
            self.game_screen(g, d)

        self.bg(lambda: game_details(g), done)

    def game_close(self):
        """Fecha a tela do jogo e volta para a lista (que continua como estava)."""
        if self.detail_view is not None:
            self.detail_view.destroy()
            self.detail_view = None
            self.root.unbind("<Escape>")

    def game_screen(self, g, d):
        """Tela do jogo, por cima da lista na aba Games: banner e descricao a esquerda, numeros a direita."""
        self.game_close()
        top = self.detail_view = tk.Frame(self.games_page, bg=BG)
        top.place(relx=0, rely=0, relwidth=1, relheight=1)
        top.tkraise()
        self.root.bind("<Escape>", lambda _e: self.game_close())
        name = d["info"].get("name") or g["name"]
        short = name if len(name) <= 48 else name[:46] + "..."

        head = tk.Frame(top, bg=BG)
        head.pack(fill="x", padx=10, pady=(8, 8))
        RButton(head, "< Voltar", self.game_close, kind="ghost").pack(side="left", padx=(0, 12))
        tk.Label(head, text=short, bg=BG, fg=TEXT, font=fnt(20), anchor="w").pack(
            side="left", fill="x", expand=True)
        bottom = tk.Frame(top, bg=BG)
        bottom.pack(side="bottom", fill="x", padx=10, pady=(8, 6))
        body = tk.Frame(top, bg=BG)
        body.pack(fill="both", expand=True, padx=10)

        side = tk.Frame(body, bg=SURFACE)
        side.pack(side="right", fill="y", padx=(14, 0))
        side.columnconfigure(1, weight=1)
        for i, (label, value) in enumerate(detail_rows(g, d)):
            tk.Label(side, text=label, bg=SURFACE, fg=MUTED, font=fnt(11)).grid(
                row=i, column=0, sticky="w", padx=(14, 10), pady=3)
            tk.Label(side, text=value[:24], bg=SURFACE, fg=TEXT, font=fnt(11)).grid(
                row=i, column=1, sticky="e", padx=(0, 14), pady=3)

        left = tk.Frame(body, bg=BG)
        left.pack(side="left", fill="both", expand=True)
        banner = None
        if d["banner"]:
            try:
                banner = tk.PhotoImage(data=base64.b64encode(d["banner"]))
            except tk.TclError:
                banner = None
        if banner:
            lbl = tk.Label(left, image=banner, bg=BG)
            setattr(lbl, "image", banner)  # mantem referencia enquanto a tela existir
        else:
            lbl = tk.Label(left, text="(banner indisponivel)", bg=SURFACE2, fg=MUTED, height=10)
        lbl.pack(fill="x")
        desc = tk.Text(left, height=4, wrap="word")
        desc.insert("1.0", d["info"].get("description") or "(sem descricao)")
        desc.config(state="disabled")
        desc.pack(fill="both", expand=True, pady=(8, 0))

        RButton(bottom, "Jogar", lambda: self.go(g["placeId"]), size=14).pack(side="left")

        def copy_id():
            self.root.clipboard_clear()
            self.root.clipboard_append(str(g["placeId"]))
            self.status.set("Place ID copiado.")

        RButton(bottom, "Copiar Place ID", copy_id, kind="ghost", size=14).pack(side="left", padx=6)
        if d["errors"]:
            self.status.set("Parte dos dados nao carregou - " + " | ".join(d["errors"]))

    # ---- entrar (aplica FastFlags antes, se marcado)
    def go(self, place_id, job_id=None):
        if self.cfg.get("flags_on_launch") and self.cfg["fastflags"]:
            inst = find_installs()
            if inst:
                try:
                    write_flags(inst[0]["dir"], self.cfg["fastflags"])
                except OSError as e:
                    messagebox.showwarning(APP, f"Nao consegui aplicar os FastFlags:\n{e}")
        launch(place_id, job_id)

    # ---- aba FastFlags
    def build_fflags(self, nb):
        f = ttk.Frame(nb, padding=10)
        nb.add(f, text="FastFlags")

        f.columnconfigure(1, weight=1)
        f.rowconfigure(0, weight=1)
        left = ttk.Frame(f)
        left.grid(row=0, column=0, sticky="ns", padx=(0, 14))
        right = ttk.Frame(f)
        right.grid(row=0, column=1, sticky="nsew")

        pre = ttk.LabelFrame(left, text="Atalhos", padding=10)
        pre.pack(fill="x")
        cur = self.cfg["fastflags"].get("DFIntTaskSchedulerTargetFps")
        ttk.Label(pre, text="FPS cap:").grid(row=0, column=0, sticky="w")
        self.fps_lbl = ttk.Label(pre, text="", width=9)
        self.fps_lbl.grid(row=0, column=2)
        self.fps_scale = ttk.Scale(pre, from_=FPS_MIN, to=FPS_MAX, orient="horizontal",
                                   length=160, command=self.fps_moved)
        self.fps_scale.grid(row=0, column=1, padx=6)
        fbtn = ttk.Frame(pre)
        fbtn.grid(row=1, column=0, columnspan=3, sticky="w", pady=(8, 0))
        RButton(fbtn, "Aplicar FPS", self.preset_fps).pack(side="left")
        RButton(fbtn, "Uncap", self.preset_uncap, kind="ghost").pack(side="left", padx=6)
        if cur == FPS_UNCAP:
            self.fps_scale.set(FPS_MAX)
            self.fps_lbl.config(text="Uncap")
        else:
            self.fps_scale.set(cur if isinstance(cur, int) and FPS_MIN <= cur <= FPS_MAX else 144)
        ttk.Label(pre, text="API grafica:").grid(row=2, column=0, sticky="w", pady=(10, 0))
        self.gfx_var = tk.StringVar(value="Padrao")
        ttk.Combobox(pre, textvariable=self.gfx_var, width=9, state="readonly",
                     values=("Padrao", "D3D11", "Vulkan", "OpenGL")).grid(
            row=2, column=1, sticky="w", padx=6, pady=(10, 0))
        RButton(pre, "Aplicar", self.preset_gfx).grid(row=2, column=2, pady=(10, 0))
        self.postfx_var = tk.BooleanVar(value=self.cfg["fastflags"].get("FFlagDisablePostFx") == "True")
        ttk.Checkbutton(pre, text="Desativar post-processing", variable=self.postfx_var,
                        command=self.preset_postfx).grid(row=3, column=0, columnspan=3, sticky="w", pady=(10, 0))

        ttk.Label(left, text="Versao alvo:").pack(anchor="w", pady=(12, 2))
        self.ff_target = tk.StringVar(value=TARGET_NEWEST)
        self.ff_combo = ttk.Combobox(left, textvariable=self.ff_target, state="readonly", width=30,
                                     values=[TARGET_NEWEST] + [x["folder"] for x in find_installs()])
        self.ff_combo.pack(fill="x")
        self.onlaunch_var = tk.BooleanVar(value=self.cfg.get("flags_on_launch", False))
        ttk.Checkbutton(left, text="Aplicar FastFlags na versao mais\nrecente ao clicar em Entrar",
                        variable=self.onlaunch_var, command=self.ff_toggle_launch).pack(anchor="w", pady=(8, 6))
        RButton(left, "Salvar na versao mais recente", lambda: self.ff_save(False)).pack(fill="x", pady=2)
        RButton(left, "Salvar em todas", lambda: self.ff_save(True), kind="ghost").pack(fill="x", pady=2)
        RButton(left, "Importar da versao mais recente", self.ff_import, kind="ghost").pack(fill="x", pady=2)

        row = ttk.Frame(right)
        row.pack(side="bottom", fill="x", pady=(6, 0))
        edit = ttk.Frame(right)
        edit.pack(side="bottom", fill="x", pady=(8, 0))
        self.ff_tree = ttk.Treeview(right, columns=("name", "value"), show="headings", height=8)
        self.ff_tree.heading("name", text="Flag")
        self.ff_tree.heading("value", text="Valor")
        self.ff_tree.column("name", width=300)
        self.ff_tree.column("value", width=110)
        self.ff_tree.pack(fill="both", expand=True)
        self.ff_tree.bind("<<TreeviewSelect>>", self.ff_select)
        self.ff_name = tk.StringVar()
        self.ff_val = tk.StringVar()
        ttk.Entry(edit, textvariable=self.ff_name).pack(side="left", fill="x", expand=True)
        ttk.Entry(edit, textvariable=self.ff_val, width=14).pack(side="left", padx=(6, 0))
        RButton(row, "Adicionar/Alterar", self.ff_set).pack(side="left")
        RButton(row, "Remover", self.ff_remove, kind="ghost").pack(side="left", padx=6)
        self.ff_refresh()
        if not self.cfg["fastflags"]:
            self.ff_import(silent=True)

    def ff_refresh(self):
        self.ff_tree.delete(*self.ff_tree.get_children())
        for k in sorted(self.cfg["fastflags"]):
            self.ff_tree.insert("", "end", iid=k, values=(k, self.cfg["fastflags"][k]))

    def ff_commit(self):
        save_cfg(self.cfg)
        self.ff_refresh()

    def ff_select(self, _e=None):
        s = self.ff_tree.selection()
        if s:
            self.ff_name.set(s[0])
            self.ff_val.set(str(self.cfg["fastflags"][s[0]]))

    def ff_set(self):
        k = self.ff_name.get().strip()
        if not k:
            return
        self.cfg["fastflags"][k] = parse_val(self.ff_val.get())
        self.ff_commit()

    def ff_remove(self):
        k = self.ff_name.get().strip()
        if k in self.cfg["fastflags"]:
            del self.cfg["fastflags"][k]
            self.ff_commit()

    def ff_toggle_launch(self):
        self.cfg["flags_on_launch"] = self.onlaunch_var.get()
        save_cfg(self.cfg)

    def fps_moved(self, v):
        self.fps_lbl.config(text=f"{int(float(v))} FPS")

    def preset_fps(self):
        self.cfg["fastflags"]["DFIntTaskSchedulerTargetFps"] = int(float(self.fps_scale.get()))
        self.ff_commit()

    def preset_uncap(self):
        self.cfg["fastflags"]["DFIntTaskSchedulerTargetFps"] = FPS_UNCAP
        self.fps_scale.set(FPS_MAX)
        self.fps_lbl.config(text="Uncap")
        self.ff_commit()

    def preset_gfx(self):
        keys = {"D3D11": "FFlagDebugGraphicsPreferD3D11",
                "Vulkan": "FFlagDebugGraphicsPreferVulkan",
                "OpenGL": "FFlagDebugGraphicsPreferOpenGL"}
        for k in keys.values():
            self.cfg["fastflags"].pop(k, None)
        if self.gfx_var.get() in keys:
            self.cfg["fastflags"][keys[self.gfx_var.get()]] = "True"
        self.ff_commit()

    def preset_postfx(self):
        if self.postfx_var.get():
            self.cfg["fastflags"]["FFlagDisablePostFx"] = "True"
        else:
            self.cfg["fastflags"].pop("FFlagDisablePostFx", None)
        self.ff_commit()

    def ff_targets(self, all_versions):
        inst = find_installs()
        if all_versions:
            return inst
        for x in inst:
            if x["folder"] == self.ff_target.get():
                return [x]
        return inst[:1]

    def ff_save(self, all_versions):
        targets = self.ff_targets(all_versions)
        if not targets:
            messagebox.showwarning(APP, "Nenhuma versao com RobloxPlayerBeta.exe encontrada.")
            return
        ok = 0
        for x in targets:
            try:
                write_flags(x["dir"], self.cfg["fastflags"])
                ok += 1
            except OSError as e:
                messagebox.showerror(APP, f"{x['folder']}:\n{e}")
        self.status.set(f"FastFlags gravados em {ok} versao(oes). Reinicie o Roblox para valer.")

    def ff_import(self, silent=False):
        t = self.ff_targets(False)
        if not t:
            return
        try:
            path, data = read_flags(t[0]["dir"])
        except (OSError, ValueError) as e:
            if not silent:
                messagebox.showinfo(APP, f"Nada para importar de {t[0]['folder']}:\n{e}")
            return
        self.cfg["fastflags"] = data
        self.ff_commit()
        self.status.set(f"{len(data)} flags importadas de {t[0]['folder']}\\ClientSettings\\{os.path.basename(path)}.")

    # ---- aba Textures
    def build_textures(self, nb):
        f = ttk.Frame(nb, padding=10)
        nb.add(f, text="Textures")
        self.tex_busy = False
        self._tex_sync = False
        f.columnconfigure(1, weight=1)
        f.rowconfigure(0, weight=1)
        left = ttk.Frame(f)
        left.grid(row=0, column=0, sticky="ns", padx=(0, 14))
        right = ttk.Frame(f)
        right.grid(row=0, column=1, sticky="nsew")

        ttk.Label(left, text="Versao:").pack(anchor="w")
        r0 = ttk.Frame(left)
        r0.pack(fill="x", pady=(2, 0))
        self.tex_target = tk.StringVar(value=TARGET_NEWEST)
        self.tex_combo = ttk.Combobox(r0, textvariable=self.tex_target, state="readonly", width=22,
                                      values=[TARGET_NEWEST] + [x["folder"] for x in find_installs()])
        self.tex_combo.pack(side="left", fill="x", expand=True, padx=(0, 6))
        self.tex_combo.bind("<<ComboboxSelected>>", lambda _e: self.tex_load_folders())
        RButton(r0, "Recarregar", self.tex_load_folders, kind="ghost", pady=5).pack(side="left")

        col = ttk.LabelFrame(left, text="Cor", padding=8)
        col.pack(fill="x", pady=8)
        self.tex_rgb = [128, 128, 128]
        self.tex_scales = []
        for i, name in enumerate("RGB"):
            ttk.Label(col, text=name, width=2).grid(row=i, column=0)
            sc = ttk.Scale(col, from_=0, to=255, orient="horizontal", length=200,
                           command=lambda v, i=i: self.tex_moved(i, v))
            sc.grid(row=i, column=1, columnspan=2, sticky="ew", padx=6, pady=1)
            self.tex_scales.append(sc)
        self.tex_swatch = tk.Label(col, width=6, height=4, relief="flat")
        self.tex_swatch.grid(row=0, column=3, rowspan=3, padx=6, sticky="ns")
        self.tex_hex = tk.StringVar()
        ent = ttk.Entry(col, textvariable=self.tex_hex, width=9)
        ent.grid(row=3, column=0, columnspan=2, sticky="w", pady=(8, 0))
        ent.bind("<Return>", lambda _e: self.tex_from_hex())
        RButton(col, "Escolher cor...", self.tex_pick, kind="ghost", pady=5).grid(
            row=3, column=2, columnspan=2, sticky="e", pady=(8, 0))
        self.tex_set_color(*self.tex_rgb)

        self.tex_mode = tk.StringVar(value="solid")
        ttk.Radiobutton(left, text="Cor solida (mantem transparencia)", variable=self.tex_mode,
                        value="solid").pack(anchor="w")
        ttk.Radiobutton(left, text="Tingir (mantem luz e sombra)", variable=self.tex_mode,
                        value="tint").pack(anchor="w", pady=2)
        self.tex_other = tk.BooleanVar(value=True)
        ttk.Checkbutton(left, text="Incluir jpg/jpeg/tga/bmp", variable=self.tex_other).pack(anchor="w")

        ttk.Label(left, text="Ignorar caminhos que contenham:").pack(anchor="w", pady=(8, 2))
        self.tex_excl = tk.StringVar(value="normal, rough, metal, height, displace, emissive")
        ttk.Entry(left, textvariable=self.tex_excl).pack(fill="x")

        row = ttk.Frame(right)
        row.pack(side="bottom", fill="x", pady=(8, 0))
        self.tex_bar = ttk.Progressbar(right, mode="determinate")
        self.tex_bar.pack(side="bottom", fill="x", pady=(8, 0))
        ttk.Label(right, text="Pastas de content\\textures:").pack(anchor="w")
        self.tex_list = tk.Listbox(right, selectmode="extended", exportselection=False, height=5)
        self.tex_list.pack(fill="both", expand=True, pady=(2, 8))
        self.tex_log_txt = tk.Text(right, height=5, width=30, wrap="word", state="disabled")
        self.tex_log_txt.pack(fill="both", expand=True)
        RButton(row, "Escanear", self.tex_scan, kind="ghost").pack(side="left")
        RButton(row, "Aplicar cor", self.tex_apply).pack(side="left", padx=6)
        RButton(row, "Restaurar originais", self.tex_restore, kind="ghost").pack(side="left")
        if not HAVE_PIL:
            self.tex_logw("Pillow nao instalado. Rode: pip install pillow  (e refaca o build).")
        self.tex_load_folders()

    # cor
    def tex_set_color(self, r, g, b):
        self.tex_rgb = [r, g, b]
        self._tex_sync = True
        for sc, v in zip(self.tex_scales, self.tex_rgb):
            sc.set(v)
        self._tex_sync = False
        self.tex_refresh_color()

    def tex_refresh_color(self):
        hx = "#%02X%02X%02X" % tuple(self.tex_rgb)
        self.tex_hex.set(hx)
        self.tex_swatch.config(bg=hx)

    def tex_moved(self, i, v):
        if self._tex_sync:
            return
        self.tex_rgb[i] = int(float(v))
        self.tex_refresh_color()

    def tex_from_hex(self):
        m = re.fullmatch(r"#?([0-9a-fA-F]{6})", self.tex_hex.get().strip())
        if not m:
            messagebox.showwarning(APP, "Use o formato #RRGGBB.")
            return
        v = m.group(1)
        self.tex_set_color(int(v[0:2], 16), int(v[2:4], 16), int(v[4:6], 16))

    def tex_pick(self):
        rgb, _hx = colorchooser.askcolor(color=self.tex_hex.get(), title="Cor das texturas")
        if rgb:
            self.tex_set_color(*(int(round(c)) for c in rgb))

    # util
    def tex_logw(self, msg, clear=False):
        t = self.tex_log_txt
        t.config(state="normal")
        if clear:
            t.delete("1.0", "end")
        t.insert("end", msg + "\n")
        t.see("end")
        t.config(state="disabled")

    def tex_install(self):
        inst = find_installs()
        for x in inst:
            if x["folder"] == self.tex_target.get():
                return x
        return inst[0] if inst else None

    def tex_dir(self, x):
        return os.path.join(x["dir"], "content", "textures")

    def tex_load_folders(self):
        self.tex_list.delete(0, "end")
        x = self.tex_install()
        if not x or not os.path.isdir(self.tex_dir(x)):
            self.tex_logw("Pasta content\\textures nao encontrada nessa versao.")
            return
        names = [ROOT_GROUP] + sorted(
            n for n in os.listdir(self.tex_dir(x)) if os.path.isdir(os.path.join(self.tex_dir(x), n)))
        for n in names:
            self.tex_list.insert("end", n)
        self.tex_list.select_set(0, "end")

    def tex_prepare(self):
        if not HAVE_PIL:
            messagebox.showerror(APP, "Falta o Pillow.\nRode: pip install pillow\ne refaca o build.")
            return None
        x = self.tex_install()
        if not x:
            messagebox.showwarning(APP, "Nenhuma versao com RobloxPlayerBeta.exe encontrada.")
            return None
        td = self.tex_dir(x)
        if not os.path.isdir(td):
            messagebox.showwarning(APP, f"Pasta nao existe:\n{td}")
            return None
        sel = [self.tex_list.get(i) for i in self.tex_list.curselection()]
        if not sel:
            messagebox.showwarning(APP, "Selecione ao menos uma pasta.")
            return None
        files, st = scan_textures(td, sel, self.tex_excl.get(), self.tex_other.get())
        return x, files, st

    @staticmethod
    def tex_summary(files, st):
        ns = ", ".join(f"{k}={v}" for k, v in sorted(st["nao_suportados"].items())) or "nenhum"
        return (f"{len(files)} arquivo(s) para recolorir: {st['png']} png, {st['outros']} outros.\n"
                f"Ignorados pelo filtro: {st['ignorados']}.  Tipos nao suportados (intactos): {ns}")

    def tex_scan(self):
        r = self.tex_prepare()
        if r:
            self.tex_logw(self.tex_summary(r[1], r[2]), clear=True)

    def tex_run(self, work, on_done):
        if self.tex_busy:
            return
        self.tex_busy = True
        self.tex_bar["value"] = 0

        def prog(i, n):
            if i % 5 == 0 or i == n:
                self.root.after(0, lambda: self.tex_bar.config(maximum=max(n, 1), value=i))

        def runner():
            try:
                res = work(prog)
            except Exception as e:  # noqa: BLE001
                msg = str(e)
                self.root.after(0, lambda: self.tex_finish(None, msg, on_done))
                return
            self.root.after(0, lambda: self.tex_finish(res, None, on_done))

        threading.Thread(target=runner, daemon=True).start()

    def tex_finish(self, res, err, on_done):
        self.tex_busy = False
        if err:
            self.tex_logw("Erro: " + err)
            self.status.set("Erro: " + err)
            return
        on_done(res)

    def tex_apply(self):
        r = self.tex_prepare()
        if not r:
            return
        x, files, st = r
        self.tex_logw(self.tex_summary(files, st), clear=True)
        if not files:
            return
        rgb, mode = tuple(self.tex_rgb), self.tex_mode.get()
        if not messagebox.askyesno(
                APP, f"Vai recolorir {len(files)} arquivo(s) em\n{self.tex_dir(x)}\n\n"
                     f"Os originais ficam em backup em:\n{os.path.join(TEX_BACKUP_ROOT, x['folder'])}\n\nContinuar?"):
            return

        def done(res):
            ok, errs = res
            self.tex_logw(f"Concluido: {ok} ok, {len(errs)} com erro.")
            for e in errs[:15]:
                self.tex_logw("  " + e)
            if len(errs) > 15:
                self.tex_logw(f"  ... e mais {len(errs) - 15}")
            self.status.set(f"Texturas: {ok} recoloridas, {len(errs)} erro(s). Reinicie o Roblox.")

        self.tex_run(lambda prog: apply_textures(x["dir"], x["folder"], files, rgb, mode, prog), done)

    def tex_restore(self):
        x = self.tex_install()
        if not x:
            return
        if not os.path.isdir(os.path.join(TEX_BACKUP_ROOT, x["folder"])):
            messagebox.showinfo(APP, "Nao ha backup dessa versao.")
            return
        if not messagebox.askyesno(APP, f"Restaurar as texturas originais de {x['folder']}?"):
            return

        def done(res):
            ok, errs = res
            self.tex_logw(f"Restaurado: {ok} ok, {len(errs)} com erro.", clear=True)
            for e in errs[:15]:
                self.tex_logw("  " + e)
            self.status.set(f"Texturas restauradas: {ok}.")

        self.tex_run(lambda prog: restore_textures(x["dir"], x["folder"], prog), done)

    # ---- aba Skybox (troca os sky512* de PlatformContent\pc\textures\sky)
    def build_skybox(self, nb):
        f = ttk.Frame(nb, padding=10)
        nb.add(f, text="Skybox")
        r0 = ttk.Frame(f)
        r0.pack(fill="x")
        ttk.Label(r0, text="Versao:").pack(side="left")
        self.sky_target = tk.StringVar(value=TARGET_NEWEST)
        self.sky_combo = ttk.Combobox(r0, textvariable=self.sky_target, state="readonly", width=30,
                                      values=[TARGET_NEWEST] + [x["folder"] for x in find_installs()])
        self.sky_combo.pack(side="left", padx=6)
        r1 = ttk.Frame(f)
        r1.pack(fill="x", pady=(8, 0))
        ttk.Label(r1, text="Pasta dos skyboxes:").pack(side="left")
        self.sky_src = tk.StringVar(value=self.cfg["skybox_src"])
        e = ttk.Entry(r1, textvariable=self.sky_src)
        e.pack(side="left", fill="x", expand=True, padx=6)
        e.bind("<Return>", lambda _e: self.sky_load())
        RButton(r1, "Escolher...", self.sky_choose, kind="ghost", pady=5).pack(side="left")
        RButton(r1, "Recarregar", self.sky_load, kind="ghost", pady=5).pack(side="left", padx=(6, 0))

        row = ttk.Frame(f)
        row.pack(side="bottom", fill="x", pady=(8, 0))
        RButton(row, "Aplicar skybox", self.sky_apply).pack(side="left")
        RButton(row, "Restaurar originais", self.sky_restore, kind="ghost").pack(side="left", padx=6)
        RButton(row, "Abrir pasta sky", self.sky_open, kind="ghost").pack(side="left")
        self.sky_log_txt = tk.Text(f, height=6, wrap="word", state="disabled")
        self.sky_log_txt.pack(side="bottom", fill="x", pady=(8, 0))
        ttk.Label(f, text="Skyboxes (cada pasta e um skybox; duplo clique aplica):").pack(
            anchor="w", pady=(10, 2))
        body = ttk.Frame(f)
        body.pack(fill="both", expand=True)
        self.sky_prev = ttk.Label(body, text="(sem previa)", anchor="center", width=40, foreground=MUTED)
        self.sky_prev.pack(side="right", anchor="n", padx=(12, 0))
        self.sky_list = tk.Listbox(body, selectmode="browse", exportselection=False, height=6)
        self.sky_list.pack(side="left", fill="both", expand=True)
        self.sky_list.bind("<Double-1>", lambda _e: self.sky_apply())
        self.sky_list.bind("<<ListboxSelect>>", lambda _e: self.sky_preview())
        self.sky_names = []
        self.sky_prev_cache, self.sky_prev_img = {}, None  # a referencia evita o Tk apagar a imagem
        self.sky_load()

    def sky_logw(self, msg, clear=False):
        t = self.sky_log_txt
        t.config(state="normal")
        if clear:
            t.delete("1.0", "end")
        t.insert("end", msg + "\n")
        t.see("end")
        t.config(state="disabled")

    def sky_install(self):
        inst = find_installs()
        for x in inst:
            if x["folder"] == self.sky_target.get():
                return x
        return inst[0] if inst else None

    def sky_choose(self):
        cur = self.sky_src.get().strip()
        d = filedialog.askdirectory(parent=self.root, title="Pasta com os skyboxes",
                                    initialdir=cur if os.path.isdir(cur) else os.path.expanduser("~"))
        if d:
            self.sky_src.set(os.path.normpath(d))
            self.sky_load()

    def sky_load(self):
        src = self.sky_src.get().strip()
        self.sky_list.delete(0, "end")
        self.sky_names = sky_sets(src)
        self.sky_prev_cache = {}
        if not os.path.isdir(src):
            self.sky_logw(f"Pasta nao existe: {src}", clear=True)
            self.sky_preview()
            return
        if src != self.cfg.get("skybox_src"):
            self.cfg["skybox_src"] = src  # lembra a pasta escolhida
            save_cfg(self.cfg)
        if not self.sky_names:
            self.sky_logw(f"Nenhuma subpasta em: {src}", clear=True)
            self.sky_preview()
            return
        for n in self.sky_names:
            k = len(sky_set_files(os.path.join(src, n)))
            self.sky_list.insert("end", f"{n}   ({k} arquivo(s) sky512)")
        self.sky_list.selection_set(0)
        self.sky_preview()
        self.sky_logw(f"{len(self.sky_names)} skybox(es) em {src}", clear=True)

    def sky_preview(self):
        """Mostra a imagem "! SCREENSHOT" do skybox selecionado."""
        sel = self.sky_list.curselection()
        path = None
        if sel and sel[0] < len(self.sky_names):
            path = sky_screenshot(os.path.join(self.sky_src.get().strip(), self.sky_names[sel[0]]))
        img, text = None, "(sem previa)"
        if path:
            if path not in self.sky_prev_cache:
                self.sky_prev_cache[path] = load_photo(path, SKY_PREV_W, SKY_PREV_H)
            img = self.sky_prev_cache[path]
            if img is None:
                text = "(nao consegui abrir a previa" + ("" if HAVE_PIL else "; instale o Pillow") + ")"
        self.sky_prev_img = img
        if img is not None:
            self.sky_prev.config(image=img, text="")
        else:
            self.sky_prev.config(image="", text=text)

    def sky_apply(self):
        x = self.sky_install()
        if not x:
            messagebox.showwarning(APP, "Nenhuma versao com RobloxPlayerBeta.exe encontrada.")
            return
        sel = self.sky_list.curselection()
        if not sel or sel[0] >= len(self.sky_names):
            messagebox.showwarning(APP, "Selecione um skybox na lista.")
            return
        name = self.sky_names[sel[0]]
        set_dir = os.path.join(self.sky_src.get().strip(), name)
        if not os.path.isdir(sky_dir(x["dir"])):
            messagebox.showwarning(APP, f"Pasta nao existe:\n{sky_dir(x['dir'])}")
            return

        def work():
            return apply_skybox(x["dir"], x["folder"], set_dir)

        def done(r):
            if not r["total"]:
                self.sky_logw(f"Nenhum {SKY_PREFIX}* em {sky_dir(x['dir'])}", clear=True)
                return
            self.sky_logw(f"Skybox '{name}' em {x['folder']}: {len(r['ok'])} de {r['total']} "
                          f"arquivo(s) {SKY_PREFIX} substituido(s).", clear=True)
            if r["kept"]:
                self.sky_logw(f"Voltaram ao original (o skybox nao traz): {', '.join(r['kept'])}")
            if r["extras"]:
                self.sky_logw(f"Sem correspondente no Roblox (ignorados): {', '.join(r['extras'])}")
            if not r["ok"]:
                self.sky_logw("Nada casou pelo nome. No Roblox: " + (", ".join(r["game_names"]) or "-")
                              + "\nNo skybox: " + (", ".join(r["set_names"]) or "(nenhum sky512*)"))
            for e in r["errs"]:
                self.sky_logw("Erro: " + e)
            self.status.set(f"Skybox '{name}': {len(r['ok'])} arquivo(s) trocado(s), "
                            f"{len(r['errs'])} erro(s). Reinicie o Roblox.")

        self.bg(work, done)

    def sky_restore(self):
        x = self.sky_install()
        if not x:
            return
        if not os.path.isdir(os.path.join(SKY_BACKUP_ROOT, x["folder"])):
            messagebox.showinfo(APP, "Nao ha backup de skybox dessa versao.")
            return

        def work():
            return restore_textures(x["dir"], x["folder"], lambda i, n: None, SKY_BACKUP_ROOT)

        def done(res):
            ok, errs = res
            self.sky_logw(f"Restaurado: {ok} ok, {len(errs)} com erro.", clear=True)
            for e in errs[:15]:
                self.sky_logw("  " + e)
            self.status.set(f"Skybox original restaurado ({ok} arquivo(s)). Reinicie o Roblox.")

        self.bg(work, done)

    def sky_open(self):
        x = self.sky_install()
        path = sky_dir(x["dir"]) if x else ""
        if sys.platform.startswith("win") and os.path.isdir(path):
            os.startfile(path)  # type: ignore[attr-defined]
        else:
            messagebox.showinfo(APP, path + ("" if os.path.isdir(path) else "\n(pasta nao existe)"))

    # ---- aba Roblox (instalacoes locais)
    def build_install(self, nb):
        f = ttk.Frame(nb, padding=10)
        nb.add(f, text="Roblox")
        top = ttk.Frame(f)
        top.pack(fill="x")
        self.logo_img = None
        self.logo_cache = {}
        self.logo_lbl = ttk.Label(top, text="(sem logo)", width=10, anchor="center")
        self.logo_lbl.pack(side="left", padx=(0, 12))
        info = ttk.Frame(top)
        info.pack(side="left", fill="x", expand=True)
        ttk.Label(info, text="Roblox Player", font=fnt(20)).pack(anchor="w")
        self.inst_sub = tk.StringVar(value=VERSIONS_DIR)
        ttk.Label(info, textvariable=self.inst_sub, foreground=MUTED, wraplength=640).pack(anchor="w")

        cols = ("folder", "date", "size", "content")
        self.inst_tree = ttk.Treeview(f, columns=cols, show="headings", height=8, selectmode="browse")
        for c, w, t in (("folder", 250, "Versao (pasta)"), ("date", 130, "RobloxPlayerBeta.exe"),
                        ("size", 80, "Tamanho"), ("content", 70, "content/")):
            self.inst_tree.heading(c, text=t)
            self.inst_tree.column(c, width=w, anchor="w")
        self.inst_tree.pack(fill="both", expand=True, pady=8)
        self.inst_tree.bind("<<TreeviewSelect>>", lambda _e: self.inst_selected())
        self.inst_tree.bind("<Double-1>", lambda _e: self.launch_exe())

        row = ttk.Frame(f)
        row.pack(fill="x", before=self.inst_tree, side="bottom")
        row1 = ttk.Frame(row)
        row1.pack(fill="x")
        row2 = ttk.Frame(row)
        row2.pack(fill="x", pady=(6, 0))
        RButton(row1, "Launch", self.launch_exe, size=14).pack(side="left")
        RButton(row1, "Atualizar", self.refresh_installs, kind="ghost", size=14).pack(side="left", padx=6)
        for i, (label, cmd) in enumerate((
                ("Abrir pasta", lambda: self.open_inst("")),
                ("Abrir ClientSettings", lambda: self.open_inst("ClientSettings")),
                ("Abrir content", lambda: self.open_inst("content")),
                ("Copiar caminho do exe", self.copy_exe))):
            RButton(row2, label, cmd, kind="ghost").pack(side="left", padx=(0 if i == 0 else 6, 0))
        self.installs = []
        self.refresh_installs()

    def refresh_installs(self):
        self.installs = find_installs()
        self.inst_tree.delete(*self.inst_tree.get_children())
        for i, x in enumerate(self.installs):
            name = x["folder"] + ("  (mais recente)" if i == 0 else "")
            self.inst_tree.insert("", "end", iid=str(i), values=(
                name,
                time.strftime("%Y-%m-%d %H:%M", time.localtime(x["mtime"])),
                f"{x['size'] / 1048576:.1f} MB",
                "sim" if x["content"] else "nao"))
        for cb in ("ff_combo", "tex_combo", "sky_combo"):
            if hasattr(self, cb):
                getattr(self, cb).config(values=[TARGET_NEWEST] + [x["folder"] for x in self.installs])
        if self.installs:
            self.inst_tree.selection_set("0")
            self.status.set(f"{len(self.installs)} versao(oes) com RobloxPlayerBeta.exe.")
        else:
            self.set_logo(None)
            self.status.set("Nenhuma versao com RobloxPlayerBeta.exe encontrada.")

    def set_logo(self, exe):
        img = None
        if exe:
            if exe not in self.logo_cache:
                png = exe_icon_png(exe)
                try:
                    im = tk.PhotoImage(data=base64.b64encode(png)) if png else None
                    if im is not None and im.width() > 48:
                        im = im.subsample(max(1, im.width() // 48))
                    self.logo_cache[exe] = im
                except tk.TclError:
                    self.logo_cache[exe] = None
            img = self.logo_cache[exe]
        self.logo_img = img  # mantem referencia
        if img:
            self.logo_lbl.config(image=img, text="")
        else:
            self.logo_lbl.config(image="", text="(sem logo)")

    def inst_selected(self):
        x = self.sel_inst()
        if x:
            self.set_logo(x["exe"])
            self.inst_sub.set(x["dir"])

    def sel_inst(self):
        s = self.inst_tree.selection()
        if s:
            return self.installs[int(s[0])]
        return self.installs[0] if self.installs else None

    def launch_exe(self):
        x = self.sel_inst()
        if not x:
            messagebox.showinfo(APP, "Nenhuma versao selecionada.")
            return
        if self.cfg.get("flags_on_launch") and self.cfg["fastflags"]:
            try:
                write_flags(x["dir"], self.cfg["fastflags"])
            except OSError as e:
                messagebox.showwarning(APP, f"Nao consegui aplicar os FastFlags:\n{e}")
        try:
            subprocess.Popen([x["exe"]], cwd=x["dir"])
        except OSError as e:
            messagebox.showerror(APP, f"Nao consegui iniciar:\n{x['exe']}\n{e}")
            return
        self.status.set(f"Iniciado: {x['folder']}\\RobloxPlayerBeta.exe")

    def open_inst(self, sub):
        x = self.sel_inst()
        if not x:
            return
        path = os.path.join(x["dir"], sub) if sub else x["dir"]
        if sys.platform.startswith("win") and os.path.isdir(path):
            os.startfile(path)  # type: ignore[attr-defined]
        else:
            messagebox.showinfo(APP, path + ("" if os.path.isdir(path) else "\n(pasta nao existe)"))

    def copy_exe(self):
        x = self.sel_inst()
        if x:
            self.root.clipboard_clear()
            self.root.clipboard_append(x["exe"])
            self.status.set("Caminho copiado.")


    # ---- aba Exploiting (site dentro do app, com bloqueio de anuncios)
    def build_exploiting(self, nb):
        f = ttk.Frame(nb, padding=10)
        nb.add(f, text="Exploiting")
        self.web_proc = None
        top = ttk.Frame(f)
        top.pack(fill="x")
        ttk.Label(top, text=EXPLOIT_URL, foreground=MUTED).pack(side="left")
        RButton(top, "Abrir no navegador", self.open_exploit_site, kind="ghost").pack(side="right")
        RButton(top, "Recarregar", self.web_restart).pack(side="right", padx=6)
        opts = ttk.Frame(f)
        opts.pack(fill="x", pady=(8, 0))
        self.web_ads_var = tk.BooleanVar(value=self.cfg["web_adblock"])
        self.web_dl_var = tk.BooleanVar(value=self.cfg["web_block_downloads"])
        ttk.Checkbutton(opts, text="Bloqueador de anuncios", variable=self.web_ads_var,
                        command=self.web_opts_changed).pack(side="left")
        ttk.Checkbutton(opts, text="Downloads desativados", variable=self.web_dl_var,
                        command=self.web_opts_changed).pack(side="left", padx=(20, 0))
        self.web_msg = tk.StringVar(value="Abrindo o site...")
        self.web_note = ttk.Label(f, textvariable=self.web_msg, foreground=MUTED, wraplength=760)
        self.web_note.pack(fill="x", pady=6)
        self.web_host = tk.Frame(f, bg=SURFACE)
        self.web_host.pack(fill="both", expand=True)
        # as paginas ficam empilhadas: tira o frame da tela ao trocar de aba para o site sumir junto
        nb.on_show.append(lambda page: self.web_visible(page is f))

    def web_visible(self, visible):
        if not visible:
            self.web_host.pack_forget()
            return
        self.web_host.pack(fill="both", expand=True)
        if self.web_proc is None:
            self.web_start()

    def web_opts_changed(self):
        """Salva as opcoes; o navegador embutido e outro processo, entao reinicia para aplicar."""
        self.cfg["web_adblock"] = self.web_ads_var.get()
        self.cfg["web_block_downloads"] = self.web_dl_var.get()
        save_cfg(self.cfg)
        if self.web_proc is not None:
            self.web_restart()

    def web_start(self):
        if not sys.platform.startswith("win"):
            self.web_msg.set("O navegador embutido so funciona no Windows.")
            return
        if importlib.util.find_spec("webview") is None:
            self.web_msg.set("Falta o pywebview. Rode: pip install pywebview  (e refaca o build).")
            return
        self.web_host.update_idletasks()
        try:
            os.makedirs(CFG_DIR, exist_ok=True)
            with open(WEB_LOG, "w", encoding="utf-8") as log:
                self.web_proc = subprocess.Popen(
                    webview_command(self.web_host.winfo_id(), self.cfg["web_adblock"],
                                    self.cfg["web_block_downloads"]),
                    stdout=log, stderr=log)
        except OSError as e:
            self.web_msg.set(f"Nao consegui iniciar o navegador embutido: {e}")
            return
        ads, dl = self.cfg["web_adblock"], self.cfg["web_block_downloads"]
        self.web_msg.set("Anuncios: " + ("bloqueados por lista de dominios" if ads else "liberados")
                         + "; downloads: " + ("desativados." if dl else "ativados (pede onde salvar)."))
        self.web_watch(self.web_proc)

    def web_watch(self, proc):
        if proc is not self.web_proc:
            return
        if proc.poll() is None:
            self.root.after(1000, lambda: self.web_watch(proc))
        else:
            self.web_msg.set(f"O navegador embutido fechou (codigo {proc.returncode}). Log: {WEB_LOG}")

    def web_stop(self):
        proc, self.web_proc = self.web_proc, None
        if proc and proc.poll() is None:
            proc.terminate()

    def web_restart(self):
        self.web_stop()
        self.web_start()

    def open_exploit_site(self):
        try:
            ok = webbrowser.open(EXPLOIT_URL)
        except webbrowser.Error:
            ok = False
        if ok:
            self.status.set("Site aberto no navegador: " + EXPLOIT_URL)
        else:
            messagebox.showerror(APP, f"Nao consegui abrir o navegador. Link:\n{EXPLOIT_URL}")


def main():
    ensure_res_dirs()
    fam = load_fonts()  # antes do Tk, para a fonte ja existir quando a interface subir
    root = tk.Tk()
    root.withdraw()
    if fam and fam.lower() in {f.lower() for f in tkfont.families(root)}:
        UI["family"] = fam
    apply_theme(root)
    UI["image"] = load_ui_image(260, 270)
    UI["image_small"] = load_ui_image(150, 130)
    t0 = time.time()
    splash = Splash(root)
    splash.set(15, "Carregando fonte e imagem...")
    app = App(root, splash.set)
    missing = []
    if "fredoka" not in UI["family"].lower():
        missing.append("fonte: coloque FredokaOne-Regular.ttf em fonts\\")
    if UI["image"] is None:
        missing.append("imagem: coloque loading.png em settings\\")
    if missing:
        app.status.set("Faltando - " + "  |  ".join(missing))
    while time.time() - t0 < MIN_SPLASH or splash.shown < 100:  # ate a barra completar
        splash.pump()
        time.sleep(0.02)
    splash.close()
    root.deiconify()
    try:
        root.mainloop()
    finally:
        app.web_stop()


if __name__ == "__main__":
    if len(sys.argv) == 5 and sys.argv[1] == "--webview":
        run_webview(int(sys.argv[2]), sys.argv[3] == "1", sys.argv[4] == "1")
    else:
        main()
