# Copyright (C) 2018-2026 by xcentaurix
# License: GNU General Public License v3.0

"""ymlhtml - turns screens of a Mosaic skin into HTML: the screen as the skin draws it, in a browser (PROTOTYPE).

    ymlhtml <skin.yml | skin dir | compiled skin.xml> <screen> [<screen> ...] [-o outdir] [--data fixture.json]

The skin is compiled on the fly (like ymlrender does: its code finds the layout, colors, fonts and the sources of the widgets).
The result is a directory with an index.html and a res/ folder with the fonts and pictures the screens use. Every widget
is an absolutely placed <div> with the colors, radii, gradients, fonts and the text alignment of the skin; its name is in
data-name, so that a page that knows the receiver can give it its text:

    Mosaic.show("ChannelSelection")                       the screen to show
    Mosaic.set({title: "..."})                            texts of widgets by name (or source)
    Mosaic.list("list", ["row", ...], selectedIndex)      the rows of a list
    Mosaic.value("progress", 0.4)                         a progress bar

This page fills them with made up texts (see ymlrender --data for the fixture) and lets the cursor keys and the mouse
move the selection of the first list, to show how a screen of the receiver would be driven from a browser."""

import argparse
import html
import json
import os
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ymlrender as R    # noqa: E402  pylint: disable=wrong-import-position


def css(color):
    """'rgba(r,g,b,a)' of a color of the skin (None if it has none)"""
    if not color:
        return None
    r, g, b, a = color
    return f"rgba({r},{g},{b},{a / 255:.3f})"


class Page:
    def __init__(self, skin, renderer, outdir, live=False):
        self.skin, self.renderer, self.outdir, self.live = skin, renderer, outdir, live
        self.files = {}    # name in the skin -> relative path in res/
        self.fontfaces = {}

    # ------------------------------------------------------------------ resources

    def copy(self, name, sub):
        """copies a picture or a font of the skin to res/ and returns its address, None if it is not found"""
        if not name:
            return None
        path = self.skin.findFile(name)
        if not path:
            return None
        key = (sub, os.path.normcase(path))
        if key not in self.files:
            target = os.path.join(self.outdir, "res", sub)
            os.makedirs(target, exist_ok=True)
            base = os.path.basename(path)
            shutil.copy2(path, os.path.join(target, base))
            self.files[key] = f"res/{sub}/{base}"
        return self.files[key]

    def font(self, spec):
        """(css font-family, size in px, line height) of a font spec of the skin"""
        skin = self.skin
        spec = spec or "Regular;24"
        if ";" in spec:
            face = spec.split(";")[0]
        else:
            face = skin.aliases.get(spec, ("Regular", 24))[0]
        filename = skin.fonts.get(face, skin.fonts.get("Regular", ("fonts/Roboto-Regular.ttf", 100)))[0]
        pil, px = skin.font(spec)
        if face not in self.fontfaces:
            url = self.copy(filename, "fonts") or self.copy("Roboto-Regular.ttf", "fonts")
            if url:
                self.fontfaces[face] = f'@font-face{{font-family:"{face}";src:url("{url}")}}'
        return face, px, R.lineHeight(pil, px)

    # ------------------------------------------------------------------ widgets

    def text(self, e, _w, h, text, fg, spec):
        """style and content of the text of a widget"""
        halign, valign = e.get("halign", "left"), e.get("valign", "top")
        wrap = e.get("noWrap") != "1"
        ellipsis = e.get("ellipsis", "1").lower() in {"1", "ellipsis", "enabled", "on", "true", "yes"}
        face, px, lh = self.font(spec)
        lines = max(1, h // lh)
        align = halign if halign in {"left", "right", "center"} else "left"
        items = {"top": "flex-start", "center": "center", "bottom": "flex-end"}.get(valign, "flex-start")
        style = [f"font-family:'{face}'", f"font-size:{px}px", f"line-height:{lh}px", f"color:{css(fg)}",
                 f"text-align:{align}", f"align-items:{items}"]
        inner = ["white-space:" + ("pre-wrap" if wrap else "nowrap"), "overflow:hidden", "width:100%"]
        if ellipsis:
            if wrap and lines > 1:
                inner += ["display:-webkit-box", "-webkit-box-orient:vertical", f"-webkit-line-clamp:{lines}"]
            else:
                inner += ["text-overflow:ellipsis"]
        inner += [f"max-height:{lines * lh}px"]
        return ";".join(style), ";".join(inner), html.escape(text or "")

    def widget(self, e, s, screenname, x, y, w, h, ox=0, oy=0):
        skin, rr = self.skin, self.renderer
        addon, render, nm = e.get("addon"), e.get("render"), e.get("name")
        fg = skin.rgba(e.get("foregroundColor"), skin.rgba("md_on_surface", (255, 255, 255, 255), quiet=True), quiet=True)
        back = skin.rgba(e.get("backgroundColor"), None, quiet=True)
        attrs = {"class": "w", "data-name": nm or "", "data-source": e.get("source") or "", "data-src": R.shortMark(e),
                 "data-x": x - ox, "data-y": y - oy, "data-w": w, "data-h": h, "data-ox": ox, "data-oy": oy}
        style = [f"left:{x}px", f"top:{y}px", f"width:{w}px", f"height:{h}px"]
        rad = R.radius(e)
        if rad:
            style.append(f"border-radius:{rad}px")
        body = ""

        def finish():
            attrs["style"] = ";".join(style)
            a = " ".join(f'{k}="{html.escape(str(v), True)}"' for k, v in attrs.items() if v != "")
            return f"<div {a}>{body}</div>"

        if e.get("backgroundGradient"):
            parts = [p.strip() for p in e.get("backgroundGradient").split(",")]
            cols = [css(c) for c in (skin.rgba(p, quiet=True) for p in parts) if c]
            if cols:
                style.append(f"background:linear-gradient({'to right' if 'horizontal' in parts else 'to bottom'},{','.join(cols)})")
        elif back and back[3] and e.get("transparent") != "1" or e.tag == "eLabel" and back and back[3]:
            style.append(f"background:{css(back)}")
        if e.get("borderWidth"):
            style.append(f"border:{e.get('borderWidth')}px solid {css(skin.rgba(e.get('borderColor'), (128, 128, 128, 255), quiet=True))}")

        if e.tag == "ePixmap" or render in {"Pixmap", "Picon"}:
            url = self.copy(e.get("pixmap"), "img") if (e.get("pixmap") or "").endswith(".png") else None
            attrs["data-kind"] = "pixmap"
            if url:
                body = f'<img src="{url}" draggable="false" style="width:100%;height:100%">'
            elif w > 40:
                style.append("background:rgba(255,255,255,.12)")
                style.append("border-radius:10px")
            return finish()

        if addon == "ScreenHeader":
            f = skin.rgba(e.get("titleForegroundColor"), fg, quiet=True)
            sty, inner, _ = self.text({"valign": "center", "noWrap": "1"}, w, h, "", f, e.get("titleSingleFont"))
            attrs["data-kind"] = "title"
            attrs["data-name"] = "Title"
            style.append(sty)
            style.append("display:flex")
            body = f'<span class="t" style="{inner}">{"" if self.live else html.escape(rr.data.get("title") or s.get("title") or screenname)}</span>'
            return finish()

        if addon == "ScreenButtonsBar":
            attrs["data-kind"] = "keybar"
            sty, inner, _ = self.text({"valign": "center", "noWrap": "1"}, w, h, "", skin.rgba(e.get("foregroundColor"), fg, quiet=True), e.get("font"))
            style += [sty, "display:flex", "justify-content:" + ("flex-end" if e.get("actionButtonsPos") == "farRight" else "flex-start"), "gap:34px"]
            keys = []
            for caption, key in (("Cancel", "md_key_red"), ("Save", "md_key_green"), ("Delete", "md_key_yellow"), ("", "md_key_blue")):
                if self.live is False and not caption:
                    continue
                keys.append(f'<span class="k" data-key="{key[7:]}"><i style="background:{css(skin.rgba(key, quiet=True))}"></i><span class="cap">{"" if self.live else caption}</span></span>')
            body = "".join(keys)
            return finish()

        if addon:
            if addon == "Pager":
                attrs["data-kind"] = "pager"
                attrs["data-connection"] = e.get("connection") or ""
                attrs["data-maxpages"] = e.get("maxPages") or ""
                style.append("display:flex;justify-content:center;align-items:flex-start;gap:12px")
                body = "" if self.live else '<b class="on"></b><b></b><b></b>'
            return finish()

        islist = ("listbox" in (render or "").lower() or any(k in e.attrib for k in LIST_ATTRS)
                  or (nm and ("list" in nm.lower() or nm in {"config", "menu"}) and h > 120))
        if islist:
            ih = R.coord((e.get("itemHeight") or "45").split(",")[0], skin.height) or 45
            spec = e.get("font") or e.get("EventFont") or "Regular;24"
            fgsel = skin.rgba(e.get("foregroundColorSelected") or e.get("EntryForegroundColorSelected"), skin.rgba("md_inverse_on_surface", quiet=True), quiet=True)
            bgsel = skin.rgba(e.get("backgroundColorSelected") or e.get("EntryBackgroundColorSelected"), skin.rgba("md_inverse_surface", quiet=True), quiet=True)
            selrad = R.radius(e, "itemCornerRadiusSelected") or R.radius(e, "itemCornerRadius") or rad
            face, px, _lh = self.font(spec)
            attrs["data-kind"] = "list"
            attrs["data-itemheight"] = ih
            attrs["data-rows"] = max(1, h // ih)
            style += [f"--ih:{ih}px", f"--fg:{css(fg)}", f"--fgsel:{css(fgsel)}", f"--bgsel:{css(bgsel)}", f"--selrad:{selrad}px",
                      f"font-family:'{face}'", f"font-size:{px}px", f"line-height:{ih}px", "overflow:hidden"]
            return finish()

        if render == "Progress" or nm in {"progress", "slider"} or (nm and "bar" in nm.lower() and h < 30):
            attrs["data-kind"] = "progress"
            style.append(f"background:rgba(255,255,255,.2);border-radius:{h // 2}px;overflow:hidden")
            fill = css(skin.rgba(e.get("foregroundColor"), skin.rgba("md_primary", quiet=True), quiet=True))
            body = f'<div class="fill" style="background:{fill};width:{0 if self.live else 66}%"></div>'
            return finish()

        if e.tag == "eLabel" and not e.get("text"):
            return finish()
        if render in R.NO_TEXT or (e.get("source") or "").startswith("session.VideoPicture"):
            if (e.get("source") or "").startswith("session.VideoPicture") or render == "Pig":
                attrs["data-kind"] = "video"
            return finish()
        if w < 8 or (e.get("font") or "").split(";")[-1].strip() == "0":
            return finish()
        if e.get("foregroundColor") and e.get("foregroundColor") == e.get("backgroundColor") and e.get("transparent") != "1":
            return finish()
        if not (render or e.get("source") or e.get("font") or e.get("pixmap") or e.get("pixmaps")) and e.get("alphatest"):
            return finish()    # a Pixmap whose picture the screen's code loads

        txt, _known = rr.sampleText(e, screenname, s, e.get("noWrap") != "1", h)
        if e.tag == "eLabel" and e.get("text"):
            txt = e.get("text")
        elif self.live and not e.get("text"):    # what the receiver shows is filled in by the page
            txt = ""
        sty, inner, escaped = self.text(e, w, h, txt, fg, e.get("font"))
        attrs["data-kind"] = "text"
        style += [sty, "display:flex"]
        body = f'<span class="t" style="{inner}">{escaped}</span>'
        return finish()

    def screen(self, name):
        skin = self.skin
        s = skin.screens[name]
        W, H = skin.width, skin.height
        res = (s.get("resolution") or "").split(",")
        if len(res) == 2 and res[0].strip().isdigit() and res[1].strip().isdigit():
            W, H = int(res[0]), int(res[1])
        out = []
        back = skin.rgba(s.get("backgroundColor"), None, quiet=True)
        els = [e for e in s if e.tag in {"eLabel", "widget", "ePixmap"}]
        els.sort(key=lambda e: int((R.re.match(r"-?\d+", e.get("zPosition") or "0") or R.re.match(r"0", "0")).group(0)))
        size, pos = s.get("size"), s.get("position")
        sw, sh, sx, sy = W, H, 0, 0
        if size and pos and pos != "fill":
            sx, sy, sw, sh = R.box(s, W, H)
        conditional, objects = None, set()
        for e in els:
            x, y, w, h = R.box(e, sw, sh)
            if w * h <= 4:
                continue
            if e.get("conditional"):
                conditional = conditional or e.get("conditional")
                if e.get("conditional") != conditional:
                    continue
            kind = (e.get("objectTypes") or "").split(",")[0]
            if kind and kind in objects:
                continue
            objects.add(kind)
            out.append(self.widget(e, s, name, x + sx, y + sy, w, h, sx, sy))
        bg = f"background:{css(back)};" if back and back[3] else ""
        return f'<section class="screen" id="s-{html.escape(name)}" data-w="{W}" data-h="{H}" data-sx="{sx}" data-sy="{sy}" style="width:{W}px;height:{H}px;{bg}">' + "".join(out) + "</section>"


LIST_ATTRS = ("itemHeight", "itemWidth", "selectionPixmap", "listOrientation", "itemCornerRadius", "backgroundColorSelected",
              "foregroundColorSelected")    # what only a list has (not scrollbarMode: a text that scrolls has it too)


TEMPLATE = """<!DOCTYPE html>
<html><head><meta charset="utf-8"><title>Mosaic: __NAMES__</title>
<style>
__FONTS__
html,body{margin:0;height:100%;background:#111;color:#ccc;font:14px sans-serif;overflow:hidden}
#bar{position:fixed;left:0;right:0;top:0;height:30px;background:#222;display:flex;gap:12px;align-items:center;padding:0 10px;z-index:10}
#bar a{color:#9cf;cursor:pointer}#bar a.on{color:#fff;font-weight:bold}#bar span{margin-left:auto;opacity:.6}
#stage{top:30px;background:linear-gradient(#3a6f86,#7b5a64 60%,#8e3f35)}
.hover{outline:2px solid #fc0;outline-offset:-2px}
__CSS__
</style></head><body>
<div id="bar">__LINKS__<span id="info">cursor keys / mouse: move the selection of the list</span></div>
<div id="stage" class="mosaic">__SCREENS__</div>
<script>
__JS__
const SAMPLE = __ROWS__;
addEventListener("resize", Mosaic.refit);
addEventListener("keydown", e => {
  const d = {ArrowDown: 1, ArrowUp: -1, PageDown: 8, PageUp: -8}[e.key];
  if (d) { Mosaic.move(d); e.preventDefault(); }
});
document.getElementById("stage").addEventListener("click", e => {
  const r = e.target.closest(".row"); if (r) Mosaic.pick(+r.dataset.index);
});
document.querySelectorAll("#bar a").forEach(a => a.onclick = () => Mosaic.show(a.dataset.s, SAMPLE));
Mosaic.show(document.getElementById("s-" + location.hash.slice(1)) ? location.hash.slice(1) : "__FIRST__", SAMPLE);
addEventListener("hashchange", () => location.reload());
</script></body></html>
"""


def read(name):
    with open(os.path.join(HERE, name), encoding="utf-8") as f:
        return f.read()


def clean(folder):
    """removes what an earlier run made in a folder; the Makefile.am of an install (and anything else that is not made here) stays"""
    for root, _dirs, files in os.walk(folder):
        for name in files:
            if os.path.splitext(name)[1].lower() in {".html", ".png", ".ttf", ".otf", ".css", ".js"}:
                os.remove(os.path.join(root, name))


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


def main(argv):
    p = argparse.ArgumentParser(prog="ymlhtml", description="Turns screens of a Mosaic skin into HTML (prototype).")
    p.add_argument("skin", help="skin.yml, the directory it is in, or a compiled skin.xml")
    p.add_argument("screens", nargs="*", metavar="screen", help="the screens (with --live: all by default)")
    p.add_argument("-o", dest="out", default="ymlhtml", help="the directory to write (default ymlhtml)")
    p.add_argument("-c", dest="common", help="the shared building blocks (default: Common/src/skin/<skin> next to SkinMosaic)")
    p.add_argument("--main", dest="main", help="the main skin whose fonts a plugin's skin has")
    p.add_argument("--res", dest="res", action="append", default=[], help="directory with fonts and pictures")
    p.add_argument("--data", dest="data", help="a JSON fixture, as of ymlrender")
    p.add_argument("--live", dest="live", action="store_true",
                   help="for a page that knows the receiver (WebRemoteCockpit): no made up texts, one file per screen (screens/<name>.html) "
                        "and mosaic.css, mosaic.js, fonts.css next to res/; the screens are all of the skin if none is named")
    args = p.parse_args(argv)

    path = os.path.abspath(args.skin)
    if os.path.isdir(path):
        path = os.path.join(path, "skin.yml")
    if not os.path.isfile(path):
        sys.exit(f"ymlhtml: '{args.skin}' not found")
    skindir = os.path.dirname(path)
    commondir = os.path.abspath(args.common) if args.common else R.findCommonDir(skindir)
    cinemadir = os.path.join(os.path.dirname(os.path.dirname(HERE)), "CinemaSkinCockpit", "src", "skin", os.path.basename(skindir))
    maindir = os.path.abspath(args.main) if args.main else cinemadir
    resdirs = [os.path.abspath(d) for d in args.res] + [skindir, commondir, os.path.dirname(commondir)]
    data = None
    if args.data:
        with open(args.data, encoding="utf-8") as f:
            data = json.load(f)
    xmlfile = None
    try:
        if not args.screens and not args.live:
            sys.exit("ymlhtml: name at least one screen")
        skin, xmlfile = R.build(path, args.screens or [], commondir, resdirs, maindir=maindir)
        names = [n for n in (args.screens or sorted(skin.screens)) if n in skin.screens]
        for n in args.screens:
            if n not in skin.screens:
                print(f"ymlhtml: no screen '{n}' in the skin")
        if not names:
            return 1
        renderer = R.Renderer(skin, data, False, "none", False)
        out = os.path.abspath(args.out)
        clean(os.path.join(out, "res"))
        os.makedirs(out, exist_ok=True)
        page = Page(skin, renderer, out, args.live)
        if args.live:
            clean(os.path.join(out, "screens"))
            for n in names:
                write(os.path.join(out, "screens", n + ".html"), page.screen(n))
            scales = ";".join(f"--fs-{face}:{skin.fonts[face][1] / 100:g}" for face in page.fontfaces if face in skin.fonts)
            write(os.path.join(out, "fonts.css"), "\n".join(page.fontfaces.values()) + f"\n:root{{{scales}}}\n")
            write(os.path.join(out, "mosaic.css"), read("mosaic.css"))
            write(os.path.join(out, "mosaic.js"), read("mosaic.js"))
            print(f"ymlhtml: {out}  ({len(names)} screens, {len(page.files)} files)")
            return 0
        screens = "".join(page.screen(n) for n in names)
        links = "".join(f'<a data-s="{n}">{n}</a>' for n in names)
        doc = (TEMPLATE.replace("__FONTS__", "\n".join(page.fontfaces.values())).replace("__CSS__", read("mosaic.css")).replace("__JS__", read("mosaic.js"))
               .replace("__LINKS__", links).replace("__SCREENS__", screens)
               .replace("__NAMES__", ", ".join(names)).replace("__FIRST__", names[0]).replace("__ROWS__", json.dumps(renderer.rows)))
        write(os.path.join(out, "index.html"), doc)
        print(f"ymlhtml: {os.path.join(out, 'index.html')}  ({len(names)} screens, {len(doc) // 1024} KB, {len(page.files)} files)")
        return 0
    finally:
        if xmlfile and xmlfile != path and os.path.isfile(xmlfile):
            os.remove(xmlfile)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
