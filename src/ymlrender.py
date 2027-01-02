# Copyright (C) 2018-2027 by xcentaurix
# License: GNU General Public License v3.0

"""ymlrender - draws screens of a Mosaic skin as a picture (PNG), with the colors, radii, fonts and gradients the skin says.

    ymlrender <skin.yml | skin dir | compiled skin.xml> <screen> [<screen> ...] [options]

A skin source is compiled on the fly (like ymlcompile does, but only the screens asked for), so there is nothing to
build first. The picture is not enigma2: texts are made up (see --data, --stress), a list is drawn as plain rows, addons
(header, key bar, pager) are simplified, and an eLabel replaces the pixels below it like in enigma2 instead of blending
with them. It is good for the looks, for text that does not fit, and for widgets that are off screen - not for how a list
or an addon really draws.

Besides the picture it prints what is wrong with the layout (a text its widget cuts off without an ellipsis, a widget leaving the screen, a
color or font the skin does not define), each with the .yml file and line it comes from, and with --tree the resolved
position and size of every widget with its source.

    ymlrender <skin> --lint [screen ...] [--level info] [--grid 8] [--contrast 3]

checks the layout of the screens named (all of them if none is) without drawing, and exits with 1 if it finds an error or a
warning. It looks for
  - a text that does not fit its widget and is not cut with an ellipsis (a label with ellipsis="0", a list row), with the
    texts of --data or what the widget's convert shows (a text of a widget of which nothing is known is not judged)
  - a text over another text: where the texts are, not the widgets; alternatives (the same objectTypes, another conditional, widgets
    that are shown and hidden by the receiver, widgets in the same place) are not overlaps; the same text twice (two clocks, of which
    the code shows one) is only a note
  - a text color that is hard to read on the surface it is on: a warning if it is on a dark and on a bright picture behind the screen,
    a note if only on one of them
  - a widget that reaches out of its screen, a color or a font the skin does not define, an error of the compiler
  - notes (--level info): no standard key bar in a screen that fills the display; with --grid N what is off that grid

    ymlrender <skin.yml | skin dir> <screen> [...] --diff [REV] [--to REV] [--all]

draws the screens as they were in a git revision (default HEAD) and as they are now (or in --to): a picture with the before, the
after, and the after dimmed with what changed in red and framed; per screen how many pixels changed, which widgets were added,
removed or changed (an attribute: old -> new, with its source), and the findings that are new or gone. Screens that did not change are
only named (--all draws them as well). The revision's sources and their compilation are kept, so the next diff against it is fast;
the shared Common stays as it is now in both.

The skin of a plugin has no fonts of its own: they are taken from the main skin (--main, by default CinemaSkinCockpit).

    ymlrender <skin.yml | skin dir> <screen> [...] --table [--grid 4]

shows the table a screen makes: the widgets are cut into rows where nothing crosses, every row into columns, every cell again into
rows, and so on, down to the widgets. Each level is printed as the Mosaic spec of its rows or columns (the sizes of the cells and
of the gaps between them, in order: columns: [96, 1040, 40, 648, 96]), with the sizes that are not on the grid, and cells of
a row that are nearly, not quite, at the same height. The picture is the screen dimmed, with the gaps (blue between rows, orange
between columns) and the cells. Surfaces (a panel, a fade, a track) are not cut: the widgets on them are the cells. With
several screens the x and y that most of them have in common are printed: the lines of a skeleton the screens could share.
"""

import argparse
import ast
import concurrent.futures
import hashlib
import io
import json
import operator
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import xml.etree.ElementTree as ET
from PIL import Image, ImageChops, ImageDraw, ImageFilter, ImageFont, ImageStat

HERE = os.path.dirname(os.path.abspath(__file__))
MARK = "_src"
SAMPLE_ROWS = ["Das Erste HD", "Recording settings", "Evening News 20:00", "Network", "The Long Documentary", "System", "Timer list",
               "Plugins", "Sound and picture", "Software update", "Channel scan", "Storage devices", "About this receiver", "Language",
               "Time zone", "Standby", "Restart", "Information", "Parental control", "Subtitles"]
TEXT_RENDERS = ("Label", "FixedLabel", "RunningText", "COCRunningText", "VRunningText", "Button")    # what shows the text of its source as it is
NO_TEXT = ("Pig", "Pixmap", "Picon", "Progress", "MultiPixmap", "PixmapPreview", "Slider", "Gauge", "PositionGauge", "Rect")
POPUPS = ("bouquetlist",)    # lists that the screen hides and shows over its own list on a key (enigma2's EPG)
SAMPLE_TITLE = "Evening News with Extra Material"
SAMPLE_LONG = "The Very Long Title of a Programme That Goes On and On: Part Two of the Special Edition with Extra Material"
SAMPLE_DESC = ("The selected entry is explained here in a few lines of text, so that its length and line height can be judged. "
               "A second sentence follows, to see how a longer description breaks.")
OPERATORS = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul, ast.Div: operator.floordiv, ast.FloorDiv: operator.floordiv,
             ast.USub: operator.neg, ast.UAdd: operator.pos}


# -------------------------------------------------------------------------------------------------------------- compile

def findCommonDir(skinsrc):
    """Common/src/skin/<skin> next to this tool's directory, else Common/src/skin (where the shared building blocks live)"""
    base = os.path.normpath(os.path.join(HERE, "..", "..", "Common", "src", "skin"))
    variant = os.path.join(base, os.path.basename(os.path.normpath(skinsrc)))
    return variant if os.path.isdir(variant) else base


def isSource(name):
    """a file of a skin that is a source: a .yml, and an applet_*.xml (a text that is spliced in as it is, written by hand): any
    other .xml is generated, and one left in a source directory would shadow its .yml in the include search"""
    return name.endswith(".yml") or (name.startswith("applet_") and name.endswith(".xml"))


def syncSources(src, dst, prune=True):
    """Keeps a copy of the .yml of src in dst: only the changed files are copied (several at a time: a share is slow).
    Only the sources: see isSource()."""
    source = isSource
    os.makedirs(dst, exist_ok=True)
    wanted = {}
    for entry in os.scandir(src):
        if source(entry.name) and entry.is_file():
            wanted[entry.name] = entry.stat()
    have = {entry.name: entry.stat() for entry in os.scandir(dst) if source(entry.name)}
    for name in (have.keys() - wanted.keys()) if prune else ():
        os.remove(os.path.join(dst, name))
    changed = [n for n, st in wanted.items() if n not in have or have[n].st_size != st.st_size or have[n].st_mtime_ns != st.st_mtime_ns]
    with concurrent.futures.ThreadPoolExecutor(16) as pool:
        list(pool.map(lambda n: shutil.copy2(os.path.join(src, n), os.path.join(dst, n)), changed))


def run(cmd, what):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    done = subprocess.run([sys.executable] + cmd, capture_output=True, text=True, check=False, env=env)
    if done.returncode:
        sys.exit(f"ymlrender: {what} failed:\n" + "\n".join((done.stdout + done.stderr).strip().splitlines()[-25:]))
    return done.stdout + done.stderr


def workDir(skinyml):
    """one directory per skin, kept between runs: its copy of the sources is only brought up to date"""
    key = hashlib.md5(os.path.normcase(os.path.abspath(skinyml)).encode()).hexdigest()[:12]
    return os.path.join(tempfile.gettempdir(), "ymlrender-cache", key)


def compile(skinyml, screens, commondir, work, compiler=HERE):    # pylint: disable=redefined-builtin
    """skin.yml -> compiled XML holding only the screens asked for, with an _src="file:line" on every element.
    compiler is the directory of yml2xml.py and xmlinc.py (ymlcheck has an older one for an old revision).
    Returns its path, the messages of the compiler, and the directories the marks of the sources must be mapped back from."""
    srcdir, cmndir, outdir = (os.path.join(work, d) for d in ("src", "cmn", "out"))
    syncSources(os.path.dirname(skinyml), srcdir)
    syncSources(commondir, cmndir)
    if os.path.basename(commondir) != "skin":    # the includes are also looked up in the parent of the common dir
        syncSources(os.path.dirname(commondir), cmndir, False)
    os.makedirs(outdir, exist_ok=True)
    skinxml = os.path.join(srcdir, "skin.xml")
    run([os.path.join(compiler, "yml2xml.py"), "-i", os.path.join(srcdir, os.path.basename(skinyml)), "-o", skinxml], "yml2xml")
    out = os.path.join(outdir, f"compiled_{os.getpid()}.xml")
    cmd = [os.path.join(compiler, "xmlinc.py"), "-i", skinxml, "-o", out, "-d", outdir, "-c", cmndir, "--marks"]
    for name in screens:
        cmd += ["-n", name]
    log = run(cmd, "xmlinc")
    messages = [line for line in log.splitlines() if re.search(r"(ERROR|WARNING)", line)]
    return out, messages, {os.path.normcase(srcdir): os.path.dirname(skinyml), os.path.normcase(cmndir): commondir}


# ------------------------------------------------------------------------------------------------------------ geometry

def evalExpr(node, variables):
    if isinstance(node, ast.Expression):
        return evalExpr(node.body, variables)
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
        return node.value
    if isinstance(node, ast.Name) and node.id in variables:
        return variables[node.id]
    if isinstance(node, ast.BinOp) and type(node.op) in OPERATORS:
        return OPERATORS[type(node.op)](evalExpr(node.left, variables), evalExpr(node.right, variables))
    if isinstance(node, ast.UnaryOp) and type(node.op) in OPERATORS:
        return OPERATORS[type(node.op)](evalExpr(node.operand, variables))
    raise ValueError("unsupported")


def coord(s, total, size=0):
    """a coordinate of enigma2: a number, 'center', or an expression with 'e' (the end of the parent) and 'center'"""
    s = (s or "0").strip()
    if s == "center":
        return (total - size) // 2
    s = s.replace("center", str((total - size) // 2))
    s = re.sub(r"\be\b", str(total), s)
    try:
        return int(evalExpr(ast.parse(s, mode="eval"), {}))
    except (ValueError, SyntaxError, ZeroDivisionError):
        return 0


# -------------------------------------------------------------------------------------------------------------- skin

class Skin:
    def __init__(self, xmlfile, resdirs, remap=None, width=None, height=None):
        root = ET.parse(xmlfile).getroot()
        for e in root.iter():    # the marks name the copies of the sources: name the real files
            mark = e.get(MARK)
            if mark and remap:
                for prefix, real in remap.items():
                    if os.path.normcase(mark).startswith(prefix):
                        e.set(MARK, real + mark[len(prefix):])
                        break
        self.colors = {c.get("name"): c.get("value") for c in root.iter("color") if c.get("value")}
        self.fonts = {f.get("name"): (f.get("filename"), int(f.get("scale", "100"))) for f in root.iter("font") if f.get("filename")}
        self.aliases = {a.get("name"): (a.get("font"), int(a.get("size"))) for a in root.iter("alias") if a.get("size")}
        self.screens = {s.get("name"): s for s in root.findall("screen")}
        res = root.find(".//resolution")
        self.width = width or (int(res.get("xres")) if res is not None else 1920)
        self.height = height or (int(res.get("yres")) if res is not None else 1080)
        self.resdirs = resdirs
        self.fontcache = {}
        self.findings = []    # (level, screen, message, where): level is error, warn or info
        self.lastExtent = None
        self.ctx = (None, None)    # the screen and the element being drawn: what a finding of a font or color is about

    def warn(self, screen, element, message, level="warn"):
        where = shortMark(element) if element is not None else None
        self.findings.append((level, screen, message, where))

    @property
    def warnings(self):
        return [f"{screen}: {message}" + (f"   [{where}]" if where else "") for level, screen, message, where in self.findings if level != "info"]

    def rgba(self, value, default=None, screen=None, element=None, quiet=False):
        if not value:
            return default
        resolved = self.colors.get(value, value)
        if not resolved.startswith("#"):
            if value != "transparent" and not quiet:
                self.warn(screen or self.ctx[0], element if element is not None else self.ctx[1], f"unknown color '{value}'")
            return default
        h = resolved[1:].zfill(8)
        t, r, g, b = (int(h[i:i + 2], 16) for i in (0, 2, 4, 6))
        return (r, g, b, 255 - t)

    def findFile(self, name):
        for d in self.resdirs:
            for candidate in (os.path.join(d, name), os.path.join(d, "fonts", os.path.basename(name))):
                if os.path.isfile(candidate):
                    return candidate
        return None

    def font(self, spec, default="Regular;24"):
        spec = spec or default
        if ";" in spec:
            face, size = spec.split(";")[0], int(spec.split(";")[1])
        else:
            face, size = self.aliases.get(spec, (None, 24))
            if face is None:
                self.warn(self.ctx[0], self.ctx[1], f"unknown font '{spec}'")
                face = "Regular"
        if face not in self.fonts:
            self.warn(self.ctx[0], self.ctx[1], f"unknown font face '{face}'")
        filename, scale = self.fonts.get(face, self.fonts.get("Regular", ("fonts/Roboto-Regular.ttf", 100)))
        px = max(8, size * scale // 100)
        key = (filename, px)
        if key not in self.fontcache:
            path = self.findFile(filename) or self.findFile("Roboto-Regular.ttf")
            self.fontcache[key] = ImageFont.truetype(path, px) if path else ImageFont.load_default()
        return self.fontcache[key], px


def shortMark(e):
    """file:line of the source of an element, the file without its directory"""
    mark = e.get(MARK) or ""
    return os.path.basename(mark.replace("\\", "/"))


def box(e, width, height):
    size = (e.get("size") or "0,0").split(",")
    w, h = coord(size[0], width), coord(size[1], height)
    pos = (e.get("position") or "0,0").split(",")
    if len(pos) == 1:
        pos = pos * 2
    return coord(pos[0], width, w), coord(pos[1], height, h), w, h


def radius(e, key="cornerRadius"):
    m = re.match(r"(\d+)", e.get(key) or "")
    return int(m.group(1)) if m else 0


# ------------------------------------------------------------------------------------------------------------- drawing

def put(img, layer, x, y, blend):
    """put a layer on the screen's layer at x,y (it may reach out of it): blended or, as enigma2 does it, replacing"""
    if blend:
        img.alpha_composite(layer, (max(x, 0), max(y, 0)), (max(-x, 0), max(-y, 0)))
    else:
        img.paste(layer.crop((max(-x, 0), max(-y, 0), layer.width, layer.height)), (max(x, 0), max(y, 0)))


def filled(img, x, y, w, h, fill, rad):
    if w <= 0 or h <= 0 or not fill or fill[3] == 0:
        return
    mask = Image.new("L", (w, h), 0)
    ImageDraw.Draw(mask).rounded_rectangle((0, 0, w - 1, h - 1), min(rad, w // 2, h // 2), fill=255)
    layer = Image.new("RGBA", (w, h), fill)
    layer.putalpha(mask.point(lambda v: v * fill[3] // 255))
    put(img, layer, x, y, False)


def gradient(img, x, y, w, h, spec, skin):
    parts = [p.strip() for p in spec.split(",")]
    cols = [c for c in (skin.rgba(p, quiet=True) for p in parts) if c]
    if not cols or w <= 0 or h <= 0:
        return
    horizontal = "horizontal" in parts
    n = w if horizontal else h
    layer = Image.new("RGBA", (w, h))
    d = ImageDraw.Draw(layer)
    for i in range(n):
        t = i / max(n - 1, 1) * (len(cols) - 1)
        a, b = cols[int(t)], cols[min(int(t) + 1, len(cols) - 1)]
        d.line((i, 0, i, h) if horizontal else (0, i, w, i), fill=tuple(int(a[k] + (b[k] - a[k]) * (t - int(t))) for k in range(4)))
    put(img, layer, x, y, False)


def layoutText(font, s, w, wrap):
    """the lines of s in a width of w; and whether any of them is wider than that"""
    if not wrap:
        return [s], font.getlength(s) > w
    lines, cur = [], ""
    for word in s.split(" "):
        t = (cur + " " + word).strip()
        if font.getlength(t) > w and cur:
            lines.append(cur)
            cur = word
        else:
            cur = t
    lines.append(cur)
    return lines, any(font.getlength(line) > w for line in lines)


def lineHeight(font, px):
    """the height of a line of this font, as enigma2 takes it from the font file (an estimate for a font that has none)"""
    return getattr(getattr(font, "font", None), "height", None) or int(px * 1.37)


def drawText(skin, img, x, y, w, h, s, spec, color, halign="left", valign="top", wrap=True, ellipsis=False):
    """draws s clipped to its widget; returns a description of what does not fit, else None.
    With an ellipsis the text is cut with "…", as on the receiver, and that is meant to be: only without one is it reported."""
    skin.lastExtent = None
    if w <= 4 or h <= 4 or not s:
        return None
    font, px = skin.font(spec)
    lh = lineHeight(font, px)
    lines, toowide = layoutText(font, s, w, wrap)
    problem = None
    if toowide and not ellipsis:
        problem = f"text '{s[:40]}' is {int(max(font.getlength(line) for line in lines))}px wide, the widget {w}px"
    capacity = max(1, h // lh)
    # cutting with an ellipsis, enigma2 keeps one line more if its letters still fit (e.g. a last line without descenders)
    if ellipsis and len(lines) > capacity and capacity * lh + font.getbbox(lines[capacity])[3] <= h:
        capacity += 1
    dropped = len(lines) > capacity
    if dropped:
        if not ellipsis:
            problem = problem or f"text needs {len(lines)} lines, the widget {h}px has room for {capacity}"
        lines = lines[:capacity]
    if ellipsis and (dropped or font.getlength(lines[-1]) > w):
        t = lines[-1]
        while t and font.getlength(t + "…") > w:
            t = t[:-1]
        lines[-1] = t + "…"
    layer = Image.new("RGBA", (w, max(h, lh)), (0, 0, 0, 0))
    d = ImageDraw.Draw(layer)
    top = 0 if valign == "top" else (h - lh * len(lines)) // 2 if valign == "center" else h - lh * len(lines)
    left, right = w, 0
    for i, line in enumerate(lines):
        lw = font.getlength(line)
        lx = 0 if halign == "left" else (w - lw) / 2 if halign == "center" else w - lw
        left, right = min(left, max(lx, 0)), max(right, min(max(lx, 0) + lw, w))
        d.text((max(lx, 0), max(top, 0) + i * lh), line, font=font, fill=color or (255, 255, 255, 255))
    put(img, layer, x, y, True)
    skin.lastExtent = (x + int(left), y + max(top, 0), int(right - left), min(lh * len(lines), h))    # where the text is: x, y, width, height
    return problem


def background(kind, width, height):
    """a stand-in for the TV picture: 'scene' (default), 'dark', 'bright', 'busy', 'none' (grey) or the path of an image"""
    if os.path.isfile(kind):
        return Image.open(kind).convert("RGBA").resize((width, height))
    tv = Image.new("RGBA", (width, height), (128, 128, 128, 255))
    if kind == "none":
        return tv
    d = ImageDraw.Draw(tv)
    sx, sy = width / 1920, height / 1080
    if kind in {"dark", "bright"}:
        base = 12 if kind == "dark" else 235
        for i in range(height):
            v = base + (i * 20 // height) * (1 if kind == "dark" else -1)
            d.line((0, i, width, i), fill=(v, v, v, 255))
        return tv
    for i in range(height):    # scene, busy
        d.line((0, i, width, i), fill=(60 + int(i / sy) // 12, 110 - int(i / sy) // 20, 130 - int(i / sy) // 14, 255))
    d.ellipse((1100 * sx, 80 * sy, 1800 * sx, 780 * sy), fill=(190, 140, 90, 255))
    d.ellipse((200 * sx, 500 * sy, 800 * sx, 1100 * sy), fill=(80, 130, 90, 255))
    count = 14 if kind == "scene" else 60    # something with detail, to see how much shows through
    for k in range(count):
        px, py = (150 + k * 120) % 1800, 100 + (k % (4 if kind == "scene" else 9)) * (230 if kind == "scene" else 100)
        d.rectangle((px * sx, py * sy, (px + 60) * sx, (py + 60) * sy), fill=(255, 255, 255, 255) if k % 2 else (20, 20, 20, 255))
    return tv


class Renderer:
    def __init__(self, skin, data, stress, bg, mark):
        self.skin, self.data, self.stress, self.bg, self.mark = skin, data or {}, stress, bg, mark
        self.rows = self.data.get("rows") or SAMPLE_ROWS
        self.records = []    # what the last draw() drew: position, size, color... of every widget, for the lint
        self.geometry = []    # (element, x, y, w, h) of every widget the last draw() drew, for the table
        self.screensize = (skin.width, skin.height)

    def record(self, e, x, y, w, h, kind, fg=None, selected=None, known=True):
        """what is drawn: a text with the color it has, a list... 'known' is false for a made up text of a widget whose content is
        not known: it is drawn, but what it does to the layout is no finding"""
        self.records.append({"e": e, "x": x, "y": y, "w": w, "h": h, "kind": kind, "fg": fg, "selected": selected, "known": known, "extent": None})

    def drawn(self, problem, known=True):
        """what a drawText gave, for the record just made: its extent and, if it is known, its problem"""
        if self.records and self.records[-1]["extent"] is None:
            self.records[-1]["extent"] = self.skin.lastExtent
        return problem if known else None

    def convertText(self, e):
        """what a widget shows, from its convert: an EventName/Name is a title, a Description a few lines, a StartTime a time..."""
        for c in e.findall("convert"):
            what = ((c.get("type") or "") + " " + (c.text or "")).lower()
            if "description" in what:
                return "desc"
            if "serviceposition" in what:    # minutes with a sign, the end time with its mark: not "90 min"
                if "endtime" in what:
                    return ">21:45"
                return "+45" if "shownoseconds" in what else "+45:00"
            if "eventname" in what and "timerange" in what:
                return "20:15 - 21:45"
            if "eventname" in what and "rating" in what:
                return "Minimum age 12 years"
            if "starttime" in what or "clocktotext" in what or "default" in what and "time" in what:
                return "20:15"
            if "endtime" in what:
                return "21:45"
            if "duration" in what or "remaining" in what:
                return "90 min"
            if "date" in what:
                return "Sat 12.12."
            if "servicename" in what:
                return "Das Erste HD"
            if "eventname" in what or "name" in what:
                return "title"
        return None

    def sampleText(self, e, screenname, s, wrap=True, height=0):
        """a text for a widget, and whether it is a fair one (from the skin, a fixture or what the widget shows) or only made up from its name"""
        name, source = e.get("name"), e.get("source")
        texts = self.data.get("text", {})
        for key in (name, source):
            if key and key in texts:
                return texts[key], True
        if e.get("text"):
            return e.get("text"), True
        if source == "Title" or name == "Title":
            return self.data.get("title") or (SAMPLE_LONG if self.stress else s.get("title") or screenname), True
        kind = self.convertText(e)
        if kind == "desc" and (not wrap or height < 70):    # a description in one line: shown as far as it goes
            kind = "title"
        if kind == "title":
            return self.data.get("title") or (SAMPLE_LONG if self.stress else SAMPLE_TITLE), True
        if kind == "desc":    # a description is longer than any box and is cut at its end: what it needs is no finding
            return SAMPLE_DESC * (2 if self.stress else 1), name in texts or source in texts
        if kind:
            return kind, True
        if source == "global.CurrentTime":
            return "20:15", True
        if height > 120:
            return SAMPLE_DESC * (2 if self.stress else 1), False
        text = (source or name or "text").split(".")[-1].replace("_", " ").capitalize()
        return (SAMPLE_LONG if self.stress and e.get("render") == "Label" else text), False

    def draw(self, screenname, bg=None):
        skin = self.skin
        s = skin.screens[screenname]
        W, H = skin.width, skin.height
        res = (s.get("resolution") or "").split(",")    # a screen of another resolution: a front panel display
        if len(res) == 2 and res[0].strip().isdigit() and res[1].strip().isdigit():
            W, H = int(res[0]), int(res[1])
        self.screensize = (W, H)
        self.records = []
        self.geometry = []
        skin.ctx = (screenname, s)
        img = Image.new("RGBA", (W, H), (0, 0, 0, 0))    # the layer of the screen
        back = skin.rgba(s.get("backgroundColor"), None, screenname, s)
        if back and back[3]:
            filled(img, 0, 0, W, H, back, 0)
        els = [e for e in s if e.tag in {"eLabel", "widget", "ePixmap"}]
        els.sort(key=lambda e: int((re.match(r"-?\d+", e.get("zPosition") or "0") or re.match(r"0", "0")).group(0)))
        size, pos = s.get("size"), s.get("position")
        sw, sh, sx, sy = W, H, 0, 0    # the widgets are placed in the screen: its size is the 'e' of their coordinates
        if size and pos and pos != "fill":
            sx, sy, sw, sh = box(s, W, H)
        problems = []    # (x, y, w, h) of what does not fit
        # a screen whose code gives it its size (a message box) is not the size it is written with
        resized = any("self.instance.resize(" in (a.text or "") for a in s.findall("applet"))
        conditional, objects = None, set()
        for e in els:
            skin.ctx = (screenname, e)
            x, y, w, h = box(e, sw, sh)
            if w * h <= 4:    # no size, or a 1x1 widget that is only there (a placeholder, a hidden widget)
                continue
            if e.get("conditional"):    # of the widgets that are shown instead of each other the first (the list or the settings)
                conditional = conditional or e.get("conditional")
                if e.get("conditional") != conditional:
                    continue
            kind = (e.get("objectTypes") or "").split(",")[0]    # the same object as a Button and Label, or as a StaticText: one of them
            if kind and kind in objects:
                continue
            objects.add(kind)
            self.geometry.append((e, x + sx, y + sy, w, h))
            if x < 0 or y < 0 or x + w > sw or y + h > sh:    # a list of cards that is wider than the screen is how a carousel scrolls
                skin.warn(screenname, e, f"{e.get('name') or e.get('source') or e.tag} at {x},{y} size {w}x{h} reaches out of the {sw}x{sh} screen",
                          "info" if resized or e.get("itemWidth") or e.get("name") == "list" else "warn")
            x, y = x + sx, y + sy
            problem = self.drawElement(img, s, screenname, e, x, y, w, h)
            if problem:
                skin.warn(screenname, e, f"{e.get('name') or e.get('source') or e.tag}: {problem}")
                problems.append((x, y, w, h))
        skin.ctx = (None, None)
        tv = background(bg or self.bg, W, H)
        tv.alpha_composite(img)
        if self.mark:
            d = ImageDraw.Draw(tv)
            for x, y, w, h in problems:
                d.rectangle((x, y, x + w, y + h), outline=(255, 0, 0, 255), width=3)
        return tv

    def drawElement(self, img, s, screenname, e, x, y, w, h):
        skin = self.skin
        addon, render, nm = e.get("addon"), e.get("render"), e.get("name")
        fg = skin.rgba(e.get("foregroundColor"), skin.rgba("md_on_surface", (255, 255, 255, 255), quiet=True), screenname, e)
        back = skin.rgba(e.get("backgroundColor"), None, screenname, e)
        halign, valign = e.get("halign", "left"), e.get("valign", "top")
        wrap = e.get("noWrap") != "1"
        # a label of enigma2 has its ellipsis on unless the skin turns it off (eLabel; the values that skin.py reads as on)
        ellipsis = e.get("ellipsis", "1").lower() in {"1", "ellipsis", "enabled", "on", "true", "yes"}
        if e.tag == "eLabel":
            if e.get("backgroundGradient"):
                gradient(img, x, y, w, h, e.get("backgroundGradient"), skin)
            else:
                filled(img, x, y, w, h, back, radius(e))
            if e.get("borderWidth"):
                ImageDraw.Draw(img).rounded_rectangle((x, y, x + w, y + h), radius(e), outline=skin.rgba(e.get("borderColor"), (128, 128, 128, 255)),
                                                      width=int(e.get("borderWidth")))
            if e.get("text"):
                self.record(e, x, y, w, h, "text", fg)
            return self.drawn(drawText(skin, img, x, y, w, h, e.get("text"), e.get("font"), fg, halign, valign, wrap, ellipsis))
        if e.tag == "ePixmap" or render in {"Pixmap", "Picon"}:
            path = skin.findFile(e.get("pixmap") or "")
            if path and path.endswith(".png"):
                put(img, Image.open(path).convert("RGBA").resize((w, h)), x, y, True)
            elif w > 40:
                filled(img, x, y, w, h, (255, 255, 255, 30), 10)
            return None
        if addon == "ScreenHeader":
            self.record(e, x, y, w, h, "text", skin.rgba(e.get("titleForegroundColor"), fg))
            return self.drawn(drawText(skin, img, x, y, w, h, self.data.get("title") or s.get("title") or screenname, e.get("titleSingleFont"),
                                       skin.rgba(e.get("titleForegroundColor"), fg), valign="center", wrap=False))
        if addon == "ScreenButtonsBar":
            self.record(e, x, y, w, h, "keybar", skin.rgba(e.get("foregroundColor"), fg))
            self.keyBar(img, e, x, y, w, h, fg)
            return None
        if addon:
            if addon == "Pager":
                for i in range(3):
                    ImageDraw.Draw(img).ellipse((x + w // 2 - 30 + i * 24, y + 6, x + w // 2 - 18 + i * 24, y + 18), fill=(255, 255, 255, 255 if i == 0 else 80))
            return None
        islist = render == "Listbox" or e.get("itemHeight") or (nm and ("list" in nm.lower() or nm in {"config", "menu"}) and h > 120)
        if islist:
            self.listRows(img, e, screenname, x, y, w, h, fg, back)
            return None
        if render == "Progress" or nm in {"progress", "slider"} or (nm and "bar" in nm.lower() and h < 30):
            filled(img, x, y, w, h, (255, 255, 255, 50), h // 2)
            path = skin.findFile(e.get("pixmap") or "")
            if path and path.endswith(".png"):    # a bar with a picture: enigma2 cuts the picture off where the bar ends
                strip = Image.open(path).convert("RGBA")
                put(img, strip.crop((0, 0, min(w * 2 // 3, strip.width), min(h, strip.height))), x, y, True)
                return None
            filled(img, x, y, w * 2 // 3, h, skin.rgba(e.get("foregroundColor"), skin.rgba("md_primary", quiet=True)), h // 2)
            return None
        if back and e.get("transparent") != "1" and back[3]:
            filled(img, x, y, w, h, back, radius(e))
        if render in NO_TEXT or e.get("name") == "PositionGauge" or (e.get("source") or "").startswith("session.VideoPicture"):    # a picture, a bar: no text
            return None
        if w < 8 or (e.get("font") or "").split(";")[-1].strip() == "0":    # a marker or a frame: no room or no size for a text
            return None
        if e.get("foregroundColor") and e.get("foregroundColor") == e.get("backgroundColor") and e.get("transparent") != "1":
            return None    # a surface that is shown with its source (a canvas under a running text): its text is not to be read
        if not (render or e.get("source") or e.get("font") or e.get("pixmap") or e.get("pixmaps")) and e.get("alphatest"):
            self.record(e, x, y, w, h, "picture")    # a Pixmap whose picture the screen's code loads
            return None
        text, known = self.sampleText(e, screenname, s, wrap, h)
        known = known and (not render or render in TEXT_RENDERS)    # another render (a rating, a volume...) shows something else than the text
        if text:
            self.record(e, x, y, w, h, "text", fg, known=known)
        return self.drawn(drawText(skin, img, x, y, w, h, text, e.get("font"), fg, halign, valign, wrap, ellipsis), known)

    def keyBar(self, img, e, x, y, w, h, fg):
        skin = self.skin
        font, _px = skin.font(e.get("font"))
        right = x + w
        for caption, key in reversed([("Cancel", "md_key_red"), ("Save", "md_key_green"), ("Delete", "md_key_yellow")]):
            tw = int(font.getlength(caption))
            right -= tw
            drawText(skin, img, right, y, tw + 4, h, caption, e.get("font"), skin.rgba(e.get("foregroundColor"), fg), valign="center", wrap=False)
            right -= 34
            ImageDraw.Draw(img).ellipse((right, y + h // 2 - 9, right + 18, y + h // 2 + 9), fill=skin.rgba(key, quiet=True))
            right -= 40

    def listRows(self, img, e, screenname, x, y, w, h, fg, back):
        skin = self.skin
        ih = coord((e.get("itemHeight") or "45").split(",")[0], skin.height) or 45
        if back and e.get("transparent") != "1":
            filled(img, x, y, w, h, back, radius(e))
        spec = e.get("font") or e.get("EventFont") or "Regular;24"
        fgsel = skin.rgba(e.get("foregroundColorSelected") or e.get("EntryForegroundColorSelected"), skin.rgba("md_inverse_on_surface", quiet=True))
        bgsel = skin.rgba(e.get("backgroundColorSelected") or e.get("EntryBackgroundColorSelected"), skin.rgba("md_inverse_surface", quiet=True))
        # the row that is selected is judged only where the preview draws one as the receiver does: a second row, one under the other
        rows = h >= 2 * ih and e.get("listOrientation") != "horizontal"
        self.record(e, x, y, w, h, "list", fg, (fgsel, bgsel, ih) if rows else None)
        for i in range(min(h // ih, len(self.rows))):
            iy = y + i * ih
            selected = i == 1
            if selected:
                filled(img, x, iy, w, ih, bgsel, radius(e, "itemCornerRadiusSelected") or radius(e, "itemCornerRadius") or radius(e))
            color = fgsel if selected else fg
            problem = drawText(skin, img, x + 16, iy, w - 32, ih, self.rows[i], spec, color, valign="center", wrap=False)
            if problem and i == 0:
                skin.warn(screenname, e, f"{e.get('name') or 'list'} row: {problem}")


LEVELS = {"error": 0, "warn": 1, "info": 2}


def luminance(c):
    """relative luminance of an (r, g, b) color, as WCAG defines it"""
    def lin(v):
        v /= 255
        return v / 12.92 if v <= 0.03928 else ((v + 0.055) / 1.055) ** 2.4
    return 0.2126 * lin(c[0]) + 0.7152 * lin(c[1]) + 0.0722 * lin(c[2])


def contrastRatio(fg, bg):
    """WCAG contrast of a text color on a background; a translucent text color is first mixed with the background"""
    a = (fg[3] if len(fg) > 3 else 255) / 255
    mixed = tuple(fg[i] * a + bg[i] * (1 - a) for i in range(3))
    hi, lo = sorted((luminance(mixed), luminance(bg)), reverse=True)
    return (hi + 0.05) / (lo + 0.05)


def medianColor(img, x, y, w, h):
    """the typical color of a region of the picture (the median: the strokes of a text do not count)"""
    x0, y0, x1, y1 = max(x, 0), max(y, 0), min(x + w, img.width), min(y + h, img.height)
    if x1 <= x0 or y1 <= y0:
        return None
    return tuple(ImageStat.Stat(img.crop((x0, y0, x1, y1)).convert("RGB")).median)


def outlineColor(skin, e):
    """the color of the outline of a text: borderWidth and borderColor of an eLabel or a Label draw it around the letters"""
    if (e.get("borderWidth") or "0") == "0" or not e.get("borderColor") or e.get("render") not in (None, "Label", "FixedLabel"):
        return None
    return skin.rgba(e.get("borderColor"), None, quiet=True)


def placeholder(a, b):
    """a is the settings list of a shared body, shown only if the screen has one ("config", "list"), and b a list of the
    screen's own: a screen that has that has no settings"""
    return a.get("conditional") in {"config", "list"} and b.get("render") == "Listbox" and bool(b.get("source"))


def shownAtTimes(e):
    """a widget the receiver shows only at times (a ConditionalShowHide, a conditional)"""
    return bool(e.get("conditional")) or any(c.get("type") == "ConditionalShowHide" for c in e.findall("convert"))


def exclusive(a, b):
    """two widgets of which only one is shown: for the same object type (a name, a Button/Label or a StaticText of it), or
    for different values of conditional (the list or the settings)"""
    if a.get("name") in POPUPS or b.get("name") in POPUPS:
        return True
    if any(placeholder(one, other) for one, other in ((a, b), (b, a))):
        return True
    ca, cb = a.get("conditional"), b.get("conditional")
    if ca and cb and ca != cb:
        return True
    if shownAtTimes(a) and shownAtTimes(b):    # both are shown and hidden by the receiver: they are alternatives, or one of a few
        return True
    oa, ob = (a.get("objectTypes") or "").split(",")[0], (b.get("objectTypes") or "").split(",")[0]
    return bool(oa) and oa == ob


def sameText(a, b):
    """the same source with the same converts twice: they show the same text, so one of them is meant to be seen at a time (two clocks)"""
    def what(e):
        return e.get("source"), [(c.get("type"), (c.text or "").strip()) for c in e.findall("convert")]
    return bool(a.get("source")) and what(a) == what(b)


def label(e):
    return e.get("name") or e.get("source") or e.get("addon") or (e.get("text") or e.tag)[:20]


def lintScreen(renderer, name, grid=0, contrast=3.0):
    """checks one screen; the findings are added to the skin's. A text color is checked on a dark and on a bright picture
    behind the screen, as the screens are translucent."""
    skin = renderer.skin
    s = skin.screens[name]
    renderer.mark = False
    pictures = {}
    for kind in ("dark", "bright"):
        pictures[kind] = renderer.draw(name, kind)
    records = renderer.records
    W, H = renderer.screensize
    size, pos = s.get("size"), s.get("position")
    sw, sh = box(s, W, H)[2:] if size and pos and pos != "fill" else (W, H)

    # a text over another text is unreadable; a text over a plain surface is what a screen is made of, and is not looked at
    texts = [r for r in records if r["kind"] in {"text", "list", "keybar"} and r["known"]]
    for i, a in enumerate(texts):
        for b in texts[i + 1:]:
            ax, ay, aw, ah = a["extent"] or (a["x"], a["y"], a["w"], a["h"])    # where the text is, not the whole widget
            bx, by, bw, bh = b["extent"] or (b["x"], b["y"], b["w"], b["h"])
            iw, ih = min(ax + aw, bx + bw) - max(ax, bx), min(ay + ah, by + bh) - max(ay, by)
            if iw > 4 and ih > 4 and not exclusive(a["e"], b["e"]) and (a["x"], a["y"], a["w"], a["h"]) != (b["x"], b["y"], b["w"], b["h"]):
                skin.warn(name, a["e"], f"'{label(a['e'])}' and '{label(b['e'])}' overlap by {iw}x{ih}px (the other is at {shortMark(b['e'])})",
                          "info" if sameText(a["e"], b["e"]) else "warn")

    # the contrast of the text colors
    default = skin.rgba("md_on_surface", (255, 255, 255, 255), quiet=True)
    loaded = [r for r in records if r["kind"] == "picture"]
    for r in records:
        cx, cy = r["x"] + r["w"] // 2, r["y"] + r["h"] // 2
        if r["kind"] == "picture" or any(p["x"] <= cx < p["x"] + p["w"] and p["y"] <= cy < p["y"] + p["h"] for p in loaded):
            continue    # a text on a picture that is not known here (the number on a rating's star): nothing to judge it on
        checks = []    # (what, color of the text, region of the background)
        bgsel = None
        if r["kind"] == "list":
            fgsel, bgsel, ih = r["selected"] or (None, None, 0)
            checks.append(("rows", r["fg"] or default, (r["x"], r["y"], r["w"], r["h"])))
            if fgsel:
                checks.append(("the selected row", fgsel, (r["x"], r["y"] + ih, r["w"], ih)))
        else:
            checks.append(("text", r["fg"] or default, (r["x"], r["y"], r["w"], r["h"])))
        outline = outlineColor(skin, r["e"]) if r["kind"] == "text" else None
        if outline:    # the letters stand on their outline, whatever lies behind them
            checks = [c for c in checks if contrastRatio(c[1], outline) < contrast]
        for what, fg, region in checks:
            ratios = {}
            for kind, tv in pictures.items():
                # an opaque highlight is what the selected row lies on, whatever the preview has drawn over the list (a popup)
                bg = bgsel[:3] if what == "the selected row" and bgsel and bgsel[3] == 255 else medianColor(tv, *region)
                if bg:
                    ratios[kind] = contrastRatio(fg, bg)
            if ratios and min(ratios.values()) < contrast:    # wrong on every picture: a warning; only on one: it relies on the picture
                skin.warn(name, r["e"], f"{what} of '{label(r['e'])}' are hard to read: contrast {ratios.get('dark', 0):.1f}:1 on a dark, "
                          f"{ratios.get('bright', 0):.1f}:1 on a bright picture (at least {contrast:g}:1)",
                          "warn" if max(ratios.values()) < contrast else "info")

    # the standard key bar, in a screen that fills the display
    full = (sw >= W * 0.9 and sh >= H * 0.9) and not name.endswith("Summary") and renderer.screensize == (skin.width, skin.height)
    if full and not any(e.get("addon") == "ScreenButtonsBar" for e in s.iter("widget")):
        skin.warn(name, s, "no standard key bar (ScreenButtonsBar)", "info")

    # a grid
    if grid > 0:
        for e in s:
            if e.tag in {"eLabel", "widget", "ePixmap"} and e.get("size"):
                x, y, w, h = box(e, sw, sh)
                picture = e.tag == "ePixmap" or e.get("render") in {"Picon", "Pixmap"}    # sized to its picture; a line (under 8px) as thin as it is
                off = [f"{n} {v} -> {round(v / grid) * grid}" for n, v in (("x", x), ("y", y), ("width", w), ("height", h))
                       if v % grid and not (n in {"width", "height"} and (picture or v < 8))]
                if off:
                    skin.warn(name, e, f"'{label(e)}' is off the {grid}px grid: {', '.join(off)}", "info")


def printFindings(skin, level, order):
    """the findings, the worst first; the same finding of a part that several screens use is one line, with how many screens have it"""
    shown = [f for f in dict.fromkeys(skin.findings) if LEVELS[f[0]] <= level]
    rank = {n: i for i, n in enumerate(order)}
    groups = {}
    for lv, screen, message, where in shown:
        groups.setdefault((lv, message, where), []).append(screen)
    lines = []
    for (lv, message, where), screens in groups.items():
        first = min(screens, key=lambda n: rank.get(n, -1))
        lines.append((rank.get(first, -1), LEVELS[lv], lv, first + (f" +{len(screens) - 1}" if len(screens) > 1 else ""), message, where))
    for _rank, _lv, lv, screen, message, where in sorted(lines, key=lambda t: t[:2]):
        print(f"  {lv.upper():<5} {screen or '':<26} {message}" + (f"   [{where}]" if where else ""))
    counts = {lv: sum(1 for f in dict.fromkeys(skin.findings) if f[0] == lv) for lv in LEVELS}
    return counts


def tree(skin, screenname):
    """the resolved position and size of every widget of a screen, in drawing order, with the source it comes from"""
    s = skin.screens[screenname]
    W, H = skin.width, skin.height
    els = [e for e in s if e.tag in {"eLabel", "widget", "ePixmap"}]
    els.sort(key=lambda e: int((re.match(r"-?\d+", e.get("zPosition") or "0") or re.match(r"0", "0")).group(0)))
    lines = [f"screen {screenname}  {s.get('position')} {s.get('size')}  [{shortMark(s)}]"]
    for e in els:
        x, y, w, h = box(e, W, H)
        what = e.get("name") or e.get("source") or e.get("addon") or e.get("text", "")[:24]
        kind = e.get("render") or e.get("addon") or e.tag
        lines.append(f"  {x:>5},{y:<5} {w:>5}x{h:<5} z{e.get('zPosition') or '0':<4} {kind:<12} {what:<24} [{shortMark(e)}]")
    return "\n".join(lines)


# ----------------------------------------------------------------------------------------------------------------- diff

def git(where, *args):
    done = subprocess.run(["git", "-C", where] + list(args), capture_output=True, check=False)
    if done.returncode:
        sys.exit(f"ymlrender: git {' '.join(args)}: {done.stderr.decode(errors='replace').strip()}")
    return done.stdout


def gitSources(skindir, rev, dst):
    """the sources of the skin directory as they were in a revision, in dst; returns the path of its skin.yml"""
    top = git(skindir, "rev-parse", "--show-toplevel").decode().strip()
    prefix = git(skindir, "rev-parse", "--show-prefix").decode().strip()
    tarball = git(top, "archive", "--format=tar", rev, "--", prefix.rstrip("/") or ".")
    os.makedirs(dst, exist_ok=True)
    with tarfile.open(fileobj=io.BytesIO(tarball)) as tar:
        for member in tar:
            name = member.name
            if member.isfile() and name.startswith(prefix) and "/" not in name[len(prefix):] and isSource(name[len(prefix):]):
                with open(os.path.join(dst, name[len(prefix):]), "wb") as f:
                    f.write(tar.extractfile(member).read())
    skinyml = os.path.join(dst, "skin.yml")
    if not os.path.isfile(skinyml):
        sys.exit(f"ymlrender: there is no skin.yml in {skindir} at {rev}")
    return skinyml


def widgetsOf(screen):
    """the widgets of a screen by a key that survives a move in the source: tag, name or source or text, render, and which one of those"""
    seen, out = {}, {}
    for e in screen:
        if e.tag in {"eLabel", "widget", "ePixmap"}:
            key = (e.tag, e.get("name") or e.get("source") or e.get("addon") or e.get("text") or "", e.get("render") or "")
            seen[key] = seen.get(key, 0) + 1
            out[key + (seen[key],)] = e
    return out


def describe(key):
    return f"{key[1] or key[0]}" + (f" ({key[2]})" if key[2] else "") + (f" #{key[3]}" if key[3] > 1 else "")


def diffTree(before, after):
    """what changed between the widgets of two compilations of a screen: added, removed, and the attributes that are not the same"""
    lines = []
    wb, wa = widgetsOf(before), widgetsOf(after)
    for key, e in wa.items():
        if key not in wb:
            lines.append(f"  + {describe(key)}: position {e.get('position')} size {e.get('size')}   [{shortMark(e)}]")
            continue
        b = wb[key]
        changes = []
        for attr in sorted((set(b.attrib) | set(e.attrib)) - {MARK}):
            if b.get(attr) != e.get(attr):
                changes.append(f"{attr} {b.get(attr, '-')} -> {e.get(attr, '-')}")
        if [c.text for c in b.findall("convert")] != [c.text for c in e.findall("convert")]:
            changes.append("convert")
        if changes:
            lines.append(f"  ~ {describe(key)}: " + "; ".join(changes[:6]) + ("; ..." if len(changes) > 6 else "") + f"   [{shortMark(e)}]")
    for key, e in wb.items():
        if key not in wa:
            lines.append(f"  - {describe(key)}: position {e.get('position')} size {e.get('size')}")
    return lines


def changedAreas(mask, cell=16):
    """the rectangles around what changed in a mask (L, 255 = changed): near changes are one area"""
    small = mask.resize((mask.width // cell + 1, mask.height // cell + 1), Image.BOX).point(lambda v: 255 if v else 0).filter(ImageFilter.MaxFilter(3))
    w, h = small.size
    px = small.load()
    seen, areas = set(), []
    for sy in range(h):
        for sx in range(w):
            if px[sx, sy] and (sx, sy) not in seen:
                stack, cells = [(sx, sy)], []
                seen.add((sx, sy))
                while stack:
                    cx, cy = stack.pop()
                    cells.append((cx, cy))
                    for nx, ny in ((cx + 1, cy), (cx - 1, cy), (cx, cy + 1), (cx, cy - 1)):
                        if 0 <= nx < w and 0 <= ny < h and px[nx, ny] and (nx, ny) not in seen:
                            seen.add((nx, ny))
                            stack.append((nx, ny))
                xs, ys = [c[0] for c in cells], [c[1] for c in cells]
                areas.append((min(xs) * cell, min(ys) * cell, (max(xs) + 1) * cell, (max(ys) + 1) * cell))
    return areas


def changesPicture(before, after):
    """the picture after, dimmed, with what changed in red and framed; and how many pixels changed, in how many areas"""
    if before.size != after.size:
        before = before.resize(after.size)
    a, b = after.convert("RGB"), before.convert("RGB")
    mask = ImageChops.difference(a, b).convert("L").point(lambda v: 255 if v > 2 else 0)
    count = sum(mask.histogram()[255:])
    dim = Image.blend(a, Image.new("RGB", a.size, (0, 0, 0)), 0.6)
    red = Image.blend(a, Image.new("RGB", a.size, (255, 0, 0)), 0.3)
    out = Image.composite(red, dim, mask.filter(ImageFilter.MaxFilter(3)))
    areas = changedAreas(mask) if count else []
    d = ImageDraw.Draw(out)
    for box_ in areas[:40]:
        d.rectangle(box_, outline=(255, 255, 0), width=3)
    return out, count, len(areas)


def diffSheet(rows, scale, labels):
    """a row of before, after and changes for every screen, one below the other"""
    shown = []
    for name, tiles, note in rows:
        row = []
        for i, im in enumerate(tiles):
            im = im.convert("RGB").resize((max(1, int(im.width * scale)), max(1, int(im.height * scale))), Image.LANCZOS)
            text = f"{name}  -  {labels[i]}" + (f"  -  {note}" if i == 2 else "")
            d = ImageDraw.Draw(im)
            d.rectangle((0, 0, 8 + 7 * len(text), 18), fill=(0, 0, 0))
            d.text((4, 3), text, fill=(255, 255, 0))
            row.append(im)
        shown.append(row)
    tw, th = max(im.width for row in shown for im in row), max(im.height for row in shown for im in row)
    sheet = Image.new("RGB", (tw * 3 + 16, th * len(shown) + 8 * (len(shown) - 1)), (255, 0, 255))
    for r, row in enumerate(shown):
        for c, im in enumerate(row):
            sheet.paste(im, (c * (tw + 8), r * (th + 8)))
    return sheet


def mainFonts(skin, maindir, work):
    """The skin of a plugin declares no fonts: on the box it has those of the main skin it is used with. Takes them from
    the fonts.yml of that skin; a font the skin declares itself is kept."""
    fontsyml = os.path.join(maindir or "", "fonts.yml")
    if "Regular" in skin.fonts or not os.path.isfile(fontsyml):
        return
    os.makedirs(work, exist_ok=True)
    out = os.path.join(work, f"mainfonts_{os.getpid()}.xml")
    run([os.path.join(HERE, "yml2xml.py"), "-i", fontsyml, "-o", out], "yml2xml of the main skin's fonts")
    with open(out, encoding="utf-8") as f:    # fonts.yml holds more than one element at its top
        root = ET.fromstring("<root>" + re.sub(r"<\?xml[^>]*\?>", "", f.read()) + "</root>")
    os.remove(out)
    for f in root.iter("font"):
        if f.get("filename"):
            skin.fonts.setdefault(f.get("name"), (f.get("filename"), int(f.get("scale", "100"))))
    for a in root.iter("alias"):
        if a.get("size", "").isdigit():
            skin.aliases.setdefault(a.get("name"), (a.get("font"), int(a.get("size"))))
    skin.resdirs = list(skin.resdirs) + [maindir]


def build(path, screens, commondir, resdirs, work=None, maindir=None):
    """compile a skin (or take a compiled one) and read it: the Skin and the compiled file to remove after"""
    if path.endswith(".yml"):
        xmlfile, messages, remap = compile(path, screens, commondir, work or workDir(path))
    else:
        xmlfile, messages, remap = path, [], None
    skin = Skin(xmlfile, resdirs, remap)
    mainFonts(skin, maindir, work or workDir(path))
    for m in messages:
        skin.findings.append(("error", "(compiler)", m.strip(), None))
    return skin, xmlfile


def diffMain(args, path, skindir, commondir, resdirs, data):
    """the screens before (a revision) and after (the working tree, or --to): the pictures, what changed in the widgets, new and fixed findings"""
    if not path.endswith(".yml"):
        sys.exit("ymlrender: --diff needs the skin.yml (a skin in git), not a compiled XML")
    files = []
    try:
        def revision(rev):    # the sources of a commit and their compilation are kept: the next diff against it starts at once
            sha = git(skindir, "rev-parse", "--verify", rev + "^{commit}").decode().strip()
            base = os.path.join(workDir(path), "revisions", sha[:12])
            skinyml = os.path.join(base, "sources", "skin.yml")
            if not os.path.isfile(skinyml):
                shutil.rmtree(os.path.join(base, "sources"), ignore_errors=True)
                gitSources(skindir, sha, os.path.join(base, "sources"))
            skin, xmlfile = build(skinyml, args.screens, commondir, resdirs, os.path.join(base, "work"), args.main)
            files.append(xmlfile)
            return skin
        before = revision(args.diff)
        if args.to:
            after, label_after = revision(args.to), args.to
        else:
            after, xmlfile = build(path, args.screens, commondir, resdirs, maindir=args.main)
            files.append(xmlfile)
            label_after = "working tree"
        rb, ra = (Renderer(sk, data, args.stress, args.bg, False) for sk in (before, after))
        rows, unchanged = [], []
        for name in args.screens:
            if name not in after.screens and name not in before.screens:
                print(f"ymlrender: no screen '{name}' in the skin")
                continue
            if name not in after.screens:
                print(f"{name}: removed (it is not in {label_after})")
                continue
            if name not in before.screens:
                print(f"{name}: new (it is not in {args.diff})")
            tree_lines = diffTree(before.screens[name], after.screens[name]) if name in before.screens else []
            image_after = ra.draw(name)
            image_before = rb.draw(name) if name in before.screens else Image.new("RGBA", image_after.size, (60, 60, 60, 255))
            changes, count, areas = changesPicture(image_before, image_after)
            if not count and not tree_lines and not args.all:
                unchanged.append(name)
                continue
            print(f"{name}: {count} pixels changed in {areas} area{'s' if areas != 1 else ''}, {len(tree_lines)} widget change{'s' if len(tree_lines) != 1 else ''}")
            for line in tree_lines:
                print(line)
            rows.append((name, [image_before, image_after, changes], f"{count} px, {areas} area{'s' if areas != 1 else ''}"))
        if unchanged:
            print(f"unchanged: {', '.join(unchanged)}")
        before_f = {(lv, sc, msg) for lv, sc, msg, _ in before.findings if lv != "info" and sc in args.screens}
        after_f = {(lv, sc, msg) for lv, sc, msg, _ in after.findings if lv != "info" and sc in args.screens}
        for lv, sc, msg in sorted(after_f - before_f):
            print(f"  NEW   {lv.upper():<5} {sc}: {msg}")
        for lv, sc, msg in sorted(before_f - after_f):
            print(f"  FIXED {lv.upper():<5} {sc}: {msg}")
        if rows:
            out = args.out or (f"{rows[0][0]}_diff.png" if len(rows) == 1 else "ymlrender_diff.png")
            diffSheet(rows, args.scale or 0.34, [f"before ({args.diff})", f"after ({label_after})", "changes"]).save(out)
            print(f"ymlrender: {out}  ({len(rows)} screen{'s' if len(rows) > 1 else ''} changed)")
        else:
            print("ymlrender: nothing changed")
        return 0
    finally:
        for f in files:
            if f and os.path.isfile(f):
                os.remove(f)


# ---------------------------------------------------------------------------------------------------------------- table

def isSurface(e, w, h, W, H):
    """a surface the other widgets lie on (a panel, a fade, a track): its edges are no cut of the table, as the widgets on it are its cells"""
    return (e.tag == "eLabel" and not e.get("text")) or (w >= W * 0.9 and h >= H * 0.9)


def bands(items, axis, tol=1):
    """cut the items along an axis (0: x, 1: y) where nothing crosses: the groups of items, in order"""
    def span(it):
        return (it["x"], it["x"] + it["w"]) if axis == 0 else (it["y"], it["y"] + it["h"])
    groups, end = [], None
    for it in sorted(items, key=span):
        a, b = span(it)
        if groups and a >= end - tol:
            groups.append([it])
            end = b
        else:
            if groups:
                groups[-1].append(it)
            else:
                groups.append([it])
            end = b if end is None else max(end, b)
    return groups


def extent(items):
    return (min(i["x"] for i in items), min(i["y"] for i in items), max(i["x"] + i["w"] for i in items), max(i["y"] + i["h"] for i in items))


def tableOf(items, box_, axis):
    """the table the items make in a box: rows (axis 1) or columns (axis 0) where nothing crosses a cut, and in every cell the same again
    the other way; what cannot be cut is a cell (a widget, or widgets lying over each other)"""
    if len(items) > 1:
        for ax in (axis, 1 - axis):
            groups = bands(items, ax)
            if len(groups) > 1:
                parts, pos = [], box_[ax]
                for g in groups:
                    ext = extent(g)
                    a, b = (ext[0], ext[2]) if ax == 0 else (ext[1], ext[3])
                    if a > pos:
                        parts.append(("gap", a - pos, pos, a))
                    cell = (a, box_[1], b, box_[3]) if ax == 0 else (box_[0], a, box_[2], b)
                    parts.append(("cell", b - a, tableOf(g, cell, 1 - ax), a, b))
                    pos = b
                if pos < box_[ax + 2]:
                    parts.append(("gap", box_[ax + 2] - pos, pos, box_[ax + 2]))
                return {"kind": "columns" if ax == 0 else "rows", "box": box_, "parts": parts, "items": items}
    return {"kind": "cell", "box": box_, "items": items}


def sizes(node):
    """the sizes of the table as a Mosaic spec: the cells and the gaps between them in order"""
    return [p[1] for p in node["parts"]]


def tableLines(node, grid, indent=0, out=None):
    """the table as text: the spec of rows and columns, and the widgets in the cells"""
    out = [] if out is None else out
    pad = "  " * indent
    if node["kind"] == "cell":
        x0, y0, x1, y1 = extent(node["items"])
        what = ", ".join(label(i["e"]) for i in node["items"][:4]) + (" ..." if len(node["items"]) > 4 else "")
        mark = shortMark(node["items"][0]["e"])
        stack = f"  [{len(node['items'])} overlap]" if len(node["items"]) > 1 else ""
        out.append(f"{pad}{what}   {x0},{y0} {x1 - x0}x{y1 - y0}{stack}   [{mark}]")
        return out
    spec = sizes(node)
    odd = sorted({v for v in spec if grid and v % grid})
    out.append(f"{pad}{node['kind']}: {spec}" + (f"   not on the {grid}px grid: {odd}" if odd else ""))
    n = 0
    for part in node["parts"]:
        if part[0] == "gap":
            out.append(f"{pad}  gap {part[1]}")
            continue
        n += 1
        child = part[2]
        if child["kind"] == "cell":
            out.extend(tableLines(child, grid, indent + 1))
        else:
            out.append(f"{pad}  {'row' if node['kind'] == 'rows' else 'column'} {n}: {part[3]}..{part[4]} ({part[1]})")
            tableLines(child, grid, indent + 2, out)
    # cells of a row that are about the same, not the same: the near miss that breaks a table
    if node["kind"] == "columns":
        cells = [p[2] for p in node["parts"] if p[0] == "cell"]
        for k, name in ((1, "top"), (3, "bottom")):
            vals = sorted({extent(c["items"])[k] for c in cells})
            if len(vals) > 1 and vals[-1] - vals[0] <= 6:
                out.append(f"{pad}  ! the {name} of the cells is {' or '.join(str(v) for v in vals)}: nearly, not quite, the same")
    return out


def tableEdges(node, found=None):
    """the x and y of the edges of the cells and gaps of a table: what the screens have in common"""
    found = {"x": [], "y": []} if found is None else found
    if node["kind"] == "cell":
        return found
    for part in node["parts"]:
        a, b = (part[2], part[3]) if part[0] == "gap" else (part[3], part[4])
        found["x" if node["kind"] == "columns" else "y"] += [a, b]
        if part[0] == "cell":
            tableEdges(part[2], found)
    return found


def tablePicture(image, node):
    """the screen dimmed, with the cuts of the table: the gaps (blue between rows, orange between columns) and the cells"""
    base = Image.blend(image.convert("RGB"), Image.new("RGB", image.size, (0, 0, 0)), 0.55).convert("RGBA")
    layer = Image.new("RGBA", image.size, (0, 0, 0, 0))
    d = ImageDraw.Draw(layer)

    def walk(n):
        if n["kind"] == "cell":
            x0, y0, x1, y1 = extent(n["items"])
            d.rectangle((x0, y0, x1, y1), outline=(60, 255, 140, 255), width=2)
            return
        for part in n["parts"]:
            if part[0] == "gap":
                a, b = part[2], part[3]
                box_ = (n["box"][0], a, n["box"][2], b) if n["kind"] == "rows" else (a, n["box"][1], b, n["box"][3])
                d.rectangle(box_, fill=(0, 150, 255, 80) if n["kind"] == "rows" else (255, 150, 0, 80))
                if b - a >= 12:
                    d.text(((box_[0] + box_[2]) // 2 - 8, (box_[1] + box_[3]) // 2 - 6), str(part[1]), fill=(255, 255, 255, 255))
            else:
                walk(part[2])
    walk(node)
    base.alpha_composite(layer)
    return base


def tableMain(renderer, names, grid):
    """the table of each screen: printed, and drawn over the screen; with several screens also the lines they share"""
    tiles, lines_x, lines_y = [], {}, {}
    for name in names:
        image = renderer.draw(name)
        W, H = renderer.screensize
        items = []
        for e, x, y, w, h in renderer.geometry:
            if not isSurface(e, w, h, W, H):
                items.append({"e": e, "x": x, "y": y, "w": w, "h": h})
        print(f"screen {name}  {W}x{H}")
        if not items:
            print("  nothing but surfaces")
            continue
        node = tableOf(items, (0, 0, W, H), 1)
        for line in tableLines(node, grid, 1):
            print(line)
        edges = tableEdges(node)
        for axis, store in (("x", lines_x), ("y", lines_y)):
            for v in set(edges[axis]):
                if 0 < v < (W if axis == "x" else H):
                    store.setdefault(v, []).append(name)
        tiles.append((name, tablePicture(image, node)))
    if len(names) > 1:
        for axis, store in (("x", lines_x), ("y", lines_y)):
            common = sorted(((len(v), k) for k, v in store.items() if len(v) >= max(2, (len(names) + 1) // 2)), reverse=True)
            print(f"lines {axis} in at least half of the screens: " + (", ".join(f"{k} ({n})" for n, k in sorted(common, key=lambda t: t[1])) or "none"))
    return tiles


# ----------------------------------------------------------------------------------------------------------------- main

def parseArgs(argv):
    p = argparse.ArgumentParser(prog="ymlrender", description="Draws screens of a Mosaic skin as a picture and reports layout problems.")
    p.add_argument("skin", help="skin.yml, the directory it is in, or a compiled skin.xml")
    p.add_argument("screens", nargs="*", metavar="screen", help="name of a screen (with --lint: all screens by default)")
    p.add_argument("-o", dest="out", help="the PNG (default: <screen>.png, or ymlrender.png for several screens)")
    p.add_argument("-c", dest="common", help="the shared building blocks (default: Common/src/skin/<skin> next to SkinMosaic)")
    p.add_argument("--main", dest="main", help="the main skin whose fonts a plugin's skin has (default: CinemaSkinCockpit/src/skin/<skin> next to SkinMosaic)")
    p.add_argument("--res", dest="res", help="directory with fonts and pictures (several allowed, the skin's own directory is always used)", action="append", default=[])
    p.add_argument("--bg", dest="bg", default="scene", help="behind the screen: scene (default), busy, dark, bright, none, or a picture")
    p.add_argument("--data", dest="data", help='a JSON file with {"title": ..., "rows": [...], "text": {"<widget name or source>": "..."}}')
    p.add_argument("--stress", dest="stress", action="store_true", help="long titles and descriptions, to see what does not fit")
    p.add_argument("--scale", dest="scale", type=float, help="size of the picture (default 1 for a screen, 0.5 for several)")
    p.add_argument("--tree", dest="tree", action="store_true", help="print position, size and source of every widget")
    p.add_argument("--no-marks", dest="marks", action="store_false", help="no red frame around what does not fit")
    p.add_argument("--keep", dest="keep", action="store_true", help="keep the compiled XML (printed)")
    p.add_argument("--lint", dest="lint", action="store_true",
                   help="check the layout of the screens (all of them if none is named) and print what is wrong, with its source; "
                        "no picture unless -o is given. Exit code 1 if there is an error or a warning")
    p.add_argument("--level", dest="level", choices=list(LEVELS), default="warn", help="the least severe findings to print (default warn; info adds e.g. a missing key bar)")
    p.add_argument("--grid", dest="grid", type=int, default=0, help="lint: report what is not on a grid of this many pixels (info)")
    p.add_argument("--contrast", dest="contrast", type=float, default=3.0, help="lint: the least contrast ratio of a text (default 3, WCAG large text)")
    p.add_argument("--diff", dest="diff", nargs="?", const="HEAD", metavar="REV",
                   help="draw the screens as they were in a git revision (default HEAD) and as they are now: a picture of before, after and "
                        "what changed, which widgets changed, and the findings that are new or gone")
    p.add_argument("--to", dest="to", metavar="REV", help="with --diff: compare with this revision instead of the working tree")
    p.add_argument("--all", dest="all", action="store_true", help="with --diff: also the screens that did not change")
    p.add_argument("--table", dest="table", action="store_true",
                   help="the table the screens make: where nothing crosses, rows and columns (and in each cell the same again), with the sizes "
                        "of cells and gaps as a Mosaic spec, drawn over the screen; with several screens also the lines they share")
    args = p.parse_args(argv)
    if sum(bool(x) for x in (args.diff, args.lint, args.table)) > 1:
        p.error("--diff, --lint and --table do not go together")
    if (args.to or args.all) and not args.diff:
        p.error("--to and --all are for --diff")
    if not args.lint and not args.screens:
        p.error("name at least one screen, or use --lint")
    return args


def sheetOf(tiles, scale):
    """one picture of the screens, two in a row; a screen of another resolution has its own size"""
    shown = []
    for name, im in tiles:
        im = im.resize((max(1, int(im.width * scale)), max(1, int(im.height * scale))), Image.LANCZOS)
        if len(tiles) > 1:
            ImageDraw.Draw(im).rectangle((0, im.height - 20, 8 + 9 * len(name), im.height), fill=(0, 0, 0, 255))
            ImageDraw.Draw(im).text((4, im.height - 17), name, fill=(255, 255, 0, 255))
        shown.append(im)
    cols = 2 if len(shown) > 1 else 1
    rows = (len(shown) + cols - 1) // cols
    cw, ch = max(im.width for im in shown), max(im.height for im in shown)
    sheet = Image.new("RGBA", (cw * cols + 8 * (cols - 1), ch * rows + 8 * (rows - 1)), (255, 0, 255, 255))
    for i, im in enumerate(shown):
        sheet.paste(im, ((i % cols) * (cw + 8), (i // cols) * (ch + 8)))
    return sheet.convert("RGB")


def main(argv):
    args = parseArgs(argv)
    path = os.path.abspath(args.skin)
    if os.path.isdir(path):
        path = os.path.join(path, "skin.yml")
    if not os.path.isfile(path):
        sys.exit(f"ymlrender: '{args.skin}' not found")
    skindir = os.path.dirname(path)
    commondir = os.path.abspath(args.common) if args.common else findCommonDir(skindir)
    args.main = os.path.abspath(args.main) if args.main else os.path.join(
        os.path.dirname(os.path.dirname(HERE)), "CinemaSkinCockpit", "src", "skin", os.path.basename(skindir))
    xmlfile = None
    try:
        resdirs = [os.path.abspath(d) for d in args.res] + [skindir, commondir, os.path.dirname(commondir)]
        data = None
        if args.data:
            with open(args.data, encoding="utf-8") as datafile:
                data = json.load(datafile)
        if args.diff:
            return diffMain(args, path, skindir, commondir, resdirs, data)
        skin, xmlfile = build(path, args.screens, commondir, resdirs, maindir=args.main)
        if args.table:
            renderer = Renderer(skin, data, args.stress, args.bg, False)
            tiles = tableMain(renderer, [n for n in args.screens if n in skin.screens], args.grid or 4)
            for n in args.screens:
                if n not in skin.screens:
                    print(f"ymlrender: no screen '{n}' in the skin")
            if tiles:
                out = args.out or (f"{tiles[0][0]}_table.png" if len(tiles) == 1 else "ymlrender_table.png")
                sheetOf(tiles, args.scale or (1 if len(tiles) == 1 else 0.5)).save(out)
                print(f"ymlrender: {out}")
            return 0
        renderer = Renderer(skin, data, args.stress, args.bg, args.marks)
        names = args.screens or sorted(skin.screens)
        for name in names:
            if name not in skin.screens:
                print(f"ymlrender: no screen '{name}' in the skin" + (f" (compiled: {', '.join(sorted(skin.screens))})" if skin.screens else ""))
        names = [n for n in names if n in skin.screens]
        if args.tree:
            for name in names:
                print(tree(skin, name))
        tiles = []
        if args.lint:
            for name in names:
                lintScreen(renderer, name, args.grid, args.contrast)
            renderer.mark = args.marks
        if not args.lint or args.out:
            for name in names:
                tiles.append((name, renderer.draw(name)))
        if tiles:
            out = args.out or (f"{tiles[0][0]}.png" if len(tiles) == 1 else "ymlrender.png")
            sheetOf(tiles, args.scale or (1 if len(tiles) == 1 else 0.5)).save(out)
            print(f"ymlrender: {out}  ({len(tiles)} screen{'s' if len(tiles) > 1 else ''})")
        if not names and not skin.findings:
            return 1
        counts = printFindings(skin, LEVELS[args.level], names)
        print(f"ymlrender: {len(names)} screen{'s' if len(names) != 1 else ''}: {counts['error']} errors, {counts['warn']} warnings, {counts['info']} notes")
        if args.keep:
            keep = os.path.abspath("ymlrender.xml")
            shutil.copy(xmlfile, keep)
            print("ymlrender: compiled XML kept as", keep)
        return 1 if args.lint and (counts["error"] or counts["warn"]) else 0
    finally:
        if xmlfile and xmlfile != path and os.path.isfile(xmlfile):    # the compiled XML of this run (the sources stay for the next)
            os.remove(xmlfile)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
