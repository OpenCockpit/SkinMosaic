#!/usr/bin/env python3
# Copyright (C) 2018-2027 by xcentaurix
# License: GNU General Public License v3.0
"""
ymlusers - which code uses the screens of a skin

    ymlusers.py <plugin dir | skin dir | skin.yml | compiled skin.xml> [screen ...] [-o FILE] [--enigma2 DIR] [--dev DIR] [--box DIR | --no-box]

enigma2 looks for a screen by the "skinName" of its class: the name of the class unless the code sets something else, a name or a list of names of
which the first one the skin has is taken. This tool reads the code (it does not run it) and works that out for every class:

  - what __init__ does is followed in its order, with the __init__ of the bases and the values that are handed to them, so a class that always gets
    another name is not taken for a user of the screen that is called like it, and a name that is set under a condition is listed with it;
  - session.open(Class, ...) with a fixed name as an argument counts for that name;
  - a name that is put together ("menu_" + id) fits a screen if the code or the XML files of enigma2 know the rest of it;
  - the summary of a screen (<name>Summary) is asked for by everything that asks for the screen;
  - a plugin that replaces files of enigma2 (src/Screens, src/Components: PyReplace) is read with its files in place of the ones of enigma2, and
    without the other plugins that replace files.

The code is that of enigma2 (enigma2/lib/python next to the plugins), of all plugins next to SkinMosaic, and of the plugins that are installed on the
box (usr/lib/enigma2/python/Plugins, if the working tree is on its disk; --box names another directory). Of a plugin that is there only as .pyc, only
the names it contains are known: such a screen is listed as "named in compiled code". What was read is kept in the temp directory, the next run reads
only the files that have changed.

Without the name of a screen the findings are printed; with names, all about these screens. -o writes the list of all screens, as Markdown or JSON.
"""

import argparse
import ast
import concurrent.futures
import hashlib
import json
import os
import pickle
import re
import sys
import tempfile
import xml.etree.ElementTree as ET
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
DEV = os.path.dirname(os.path.dirname(HERE))
OPENERS = {"open": 0, "openWithCallback": 1, "instantiateDialog": 0, "execDialog": 0, "openScreen": 0}
SKIPPED_DIRS = {"skin", "tests", "test", "locale", "po", "__pycache__", ".git", "tools", "doc", "docs"}
REPLACED_DIRS = ("Screens", "Components", "Tools")    # of a plugin: PyReplace puts the files in them in the place of the ones of enigma2
ROOTS = {"Screen"}    # the class whose __init__ sets the name of the class
MAX_STATES = 24
ANY = "(.+)"


# ------------------------------------------------------------------------------------------------- reading a python file
# A value that becomes a skinName is kept as a small tree: ["lit", text], ["self"] (the skinName so far), ["class"] (the name of the class),
# ["var", parameter], ["attr", attribute of self], ["const", constant of the module], ["str", parts], ["list", parts], ["cat", left, right], ["alt", [[condition, value], ...]], ["unk"]

def lastName(node):
    if isinstance(node, ast.Attribute):
        return node.attr
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Call):
        return lastName(node.func)
    return ""


def isSelf(node):
    return isinstance(node, ast.Name) and node.id == "self"


def text(node, length=90):
    line = re.sub(r"\s+", " ", ast.unparse(node))
    return line if len(line) <= length else line[:length - 3] + "..."


def formatParts(template, spec):
    """the parts of "a%sb" or "a{}b": the fixed texts, and what is put in between as unknown"""
    parts = []
    for i, piece in enumerate(re.split(spec, template)):
        if i:
            parts.append(["unk"])
        if piece:
            parts.append(["lit", piece])
    return parts


def value(node, env):
    """the tree of an expression"""
    if isinstance(node, ast.Constant):
        return ["lit", node.value] if isinstance(node.value, str) else ["unk"]
    if isinstance(node, ast.Name):
        return env.get(node.id, ["const", node.id] if node.id.isupper() else ["unk"])
    if isinstance(node, ast.Attribute):
        if node.attr == "__name__" and lastName(node.value) == "__class__":
            return ["class"]
        if isSelf(node.value):
            return ["self"] if node.attr == "skinName" else ["attr", node.attr]
        return ["unk"]
    if isinstance(node, (ast.List, ast.Tuple)):
        return ["list", [value(n.value if isinstance(n, ast.Starred) else n, env) for n in node.elts]]
    if isinstance(node, ast.JoinedStr):
        return ["str", [value(n.value if isinstance(n, ast.FormattedValue) else n, env) for n in node.values]]
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        left, right = value(node.left, env), value(node.right, env)
        return ["cat", left, right] if "list" in (left[0], right[0]) or "cat" in (left[0], right[0]) else ["str", [left, right]]
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod) and isinstance(node.left, ast.Constant) and isinstance(node.left.value, str):
        parts = formatParts(node.left.value, r"%[-+ 0#]*\d*[a-z]")
        args = [value(n, env) for n in (node.right.elts if isinstance(node.right, ast.Tuple) else [node.right])]
        return ["str", [args.pop(0) if p == ["unk"] and args else p for p in parts]]
    if isinstance(node, ast.Call):
        if isinstance(node.func, ast.Attribute) and node.func.attr == "format" and isinstance(node.func.value, ast.Constant) and isinstance(node.func.value.value, str):
            return ["str", formatParts(node.func.value.value, r"\{[^}]*\}")]
        if lastName(node.func) in {"list", "tuple", "str"} and len(node.args) == 1:
            return value(node.args[0], env)
        return ["unk"]
    if isinstance(node, ast.IfExp):
        return ["alt", [[text(node.test), value(node.body, env)], [f"not ({text(node.test)})", value(node.orelse, env)]]]
    if isinstance(node, ast.BoolOp):
        return ["alt", [["", value(n, env)] for n in node.values]]
    if isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Slice):
        return value(node.value, env)
    return ["unk"]


def patternOf(node, loops):
    """the name of a widget in self[...]: a text, a regular expression for a name that is put together, or None if it is not known"""
    if isinstance(node, ast.Constant):
        return [("name", node.value)] if isinstance(node.value, str) else []
    if isinstance(node, ast.Name) and node.id in loops:
        return [("name", v) for v in loops[node.id]]
    tree = value(node, {k: ["alt", [["", ["lit", v]] for v in vs]] for k, vs in loops.items()})
    if tree[0] != "str":
        return [None]
    out = []
    for name in flat(tree):
        out.append(None if name in (None, ANY) or not re.sub(r"\(\.\+\)", "", name) else ("pattern", name) if ANY in name else ("name", plain(name)))
    return out


def plain(name):
    return re.sub(r"\\(.)", r"\1", name)


def flat(tree):
    """the names (as regular expressions) a tree of fixed texts can be"""
    if tree[0] == "lit":
        return [re.escape(tree[1])]
    if tree[0] == "alt":
        return [n for _c, t in tree[1] for n in flat(t)]
    if tree[0] == "str":
        return ["".join(p) for p in list(product(*(flat(t) for t in tree[1])))[:200]]
    return [ANY]


def loopValues(node):
    """the texts a loop runs over, if they are written there"""
    if isinstance(node, (ast.List, ast.Tuple, ast.Set)):
        values = [n.value for n in node.elts if isinstance(n, ast.Constant) and isinstance(n.value, str)]
        return values if len(values) == len(node.elts) else None
    return None


class Statements:
    """what a method does to the skinName, in its order: ["set", value, line], ["init", base, args, keywords], ["call", method],
    ["if", condition, events, events]"""

    def __init__(self, env):
        self.env = dict(env)

    def calls(self, node):
        out = []
        for c in ast.walk(node):
            if not (isinstance(c, ast.Call) and isinstance(c.func, ast.Attribute)):
                continue
            f = c.func
            if f.attr == "__init__":
                args = [value(a, self.env) for a in c.args]
                if isinstance(f.value, ast.Call) and lastName(f.value.func) == "super":
                    base = ""
                else:
                    base, args = lastName(f.value), args[1:]
                out.append(["init", base, args, {k.arg: value(k.value, self.env) for k in c.keywords if k.arg}])
            elif isinstance(f.value, ast.Attribute) and f.value.attr == "skinName" and isSelf(f.value.value) and c.args:
                added = value(c.args[-1], self.env)
                one = added if f.attr == "extend" else ["list", [added]]
                if f.attr in {"append", "extend"}:
                    out.append(["set", ["cat", ["self"], one], c.lineno])
                elif f.attr == "insert":
                    first = isinstance(c.args[0], ast.Constant) and c.args[0].value == 0
                    out.append(["set", ["cat", one, ["self"]] if first else ["cat", ["self"], one], c.lineno])
            elif isSelf(f.value):
                out.append(["call", f.attr])
        return out

    def run(self, body):
        events = []
        for s in body:
            if isinstance(s, ast.If):
                saved = dict(self.env)
                yes = self.run(s.body)
                env_yes, self.env = self.env, saved
                no = self.run(s.orelse)
                for name, tree in env_yes.items():    # a variable that is set in a branch can have both values
                    if self.env.get(name) != tree:
                        other = self.env.get(name)
                        self.env[name] = ["alt", [[text(s.test), tree]] + ([[f"not ({text(s.test)})", other]] if other else [])]
                if yes or no:
                    events.append(["if", text(s.test), yes, no])
            elif isinstance(s, (ast.For, ast.While, ast.With)):
                events += self.run(s.body)
            elif isinstance(s, ast.Try):
                events += self.run(s.body)
                for h in s.handlers:
                    sub = self.run(h.body)
                    if sub:
                        events.append(["if", "after an error", sub, []])
                events += self.run(s.orelse) + self.run(s.finalbody)
            elif isinstance(s, (ast.FunctionDef, ast.ClassDef, ast.AsyncFunctionDef)):
                continue
            else:
                events += self.calls(s)
                if isinstance(s, (ast.Assign, ast.AnnAssign)) and s.value is not None:
                    for t in s.targets if isinstance(s, ast.Assign) else [s.target]:
                        if isinstance(t, ast.Attribute) and t.attr == "skinName" and isSelf(t.value):
                            events.append(["set", value(s.value, self.env), s.lineno])
                        elif isinstance(t, ast.Name):
                            self.env[t.id] = value(s.value, self.env)
                elif isinstance(s, ast.AugAssign) and isinstance(s.target, ast.Attribute) and s.target.attr == "skinName" and isSelf(s.target.value):
                    events.append(["set", ["cat", ["self"], value(s.value, self.env)], s.lineno])
        return events


def hasSet(events):
    return any(e[0] == "set" or (e[0] == "if" and (hasSet(e[2]) or hasSet(e[3]))) for e in events)


def methodOf(node):
    args = node.args
    names = [a.arg for a in args.posonlyargs + args.args]
    defaults = dict(zip(names[len(names) - len(args.defaults):], args.defaults))
    defaults.update({a.arg: d for a, d in zip(args.kwonlyargs, args.kw_defaults) if d is not None})
    params = names + [a.arg for a in args.kwonlyargs]
    return {"params": names[1:], "defaults": {k: value(d, {}) for k, d in defaults.items()}, "events": Statements({p: ["var", p] for p in params}).run(node.body)}


def widgetNames(node, own):
    """the names X of self[X] = ... (own) or of something_else[X] = ... in a class or a function"""
    names, patterns, loose = {}, set(), False
    loops = {}
    for n in ast.walk(node):
        if isinstance(n, (ast.For, ast.comprehension)) and isinstance(n.target, ast.Name):
            values = loopValues(n.iter)
            if values:
                loops[n.target.id] = loops.get(n.target.id, []) + values
        elif isinstance(n, ast.For) and isinstance(n.target, ast.Tuple) and isinstance(n.iter, (ast.List, ast.Tuple)):    # for name, x in (("a", 1), ("b", 2)):
            for i, t in enumerate(n.target.elts):
                rows = [r.elts[i] for r in n.iter.elts if isinstance(r, (ast.Tuple, ast.List)) and len(r.elts) > i]
                if isinstance(t, ast.Name) and rows and all(isinstance(r, ast.Constant) and isinstance(r.value, str) for r in rows):
                    loops[t.id] = loops.get(t.id, []) + [r.value for r in rows]
    for n in ast.walk(node):
        if isinstance(n, ast.Assign):
            targets = [x for t in n.targets for x in (t.elts if isinstance(t, (ast.Tuple, ast.List)) else [t])]
        elif isinstance(n, ast.AnnAssign):
            targets = [n.target]
        else:
            continue
        for t in targets:
            if isinstance(t, ast.Subscript) and not isinstance(t.slice, ast.Slice) and isSelf(t.value) == own:
                for found in patternOf(t.slice, loops):
                    if found is None:
                        loose = True
                    elif found[0] == "name":
                        names.setdefault(found[1], n.lineno)
                    else:
                        patterns.add(found[1])
    return names, sorted(patterns), loose


def freeFunctions(tree):
    """the functions that are not in a class (also functions in functions): they are called with a screen, or are put into a class"""
    out, todo = [], list(tree.body)
    while todo:
        n = todo.pop()
        if isinstance(n, ast.FunctionDef):
            out.append(n)
        if not isinstance(n, (ast.ClassDef, ast.expr)):
            todo += list(ast.iter_child_nodes(n))
    return out


def sets(events, conditions=()):
    """the set events of a function with their conditions"""
    for e in events:
        if e[0] == "set":
            yield e[1], e[2], conditions
        elif e[0] == "if":
            yield from sets(e[2], conditions + (e[1],))
            yield from sets(e[3], conditions + (f"not ({e[1]})",))


def readPython(source):
    tree = ast.parse(source)
    translated = {id(a) for n in ast.walk(tree) if isinstance(n, ast.Call) and lastName(n.func) in {"_", "ngettext", "print"} for a in n.args}
    strings, imports, opens, outside = {}, set(), [], []
    classes = []
    for n in ast.walk(tree):
        if isinstance(n, ast.Constant) and isinstance(n.value, str) and id(n) not in translated and re.fullmatch(r"[\w .:/+-]{1,60}", n.value):
            strings.setdefault(n.value, n.lineno)
        elif isinstance(n, ast.ImportFrom):
            imports.add((n.module or "").split(".")[-1])
            imports.update(a.name for a in n.names)
        elif isinstance(n, ast.Import):
            imports.update(a.name.split(".")[-1] for a in n.names)
        elif isinstance(n, ast.Call) and lastName(n.func) in OPENERS:
            at = OPENERS[lastName(n.func)]
            if len(n.args) > at and isinstance(n.args[at], (ast.Name, ast.Attribute)) and not any(isinstance(a, ast.Starred) for a in n.args):
                opens.append([lastName(n.args[at]), [value(a, {}) for a in n.args[at + 1:]], {k.arg: value(k.value, {}) for k in n.keywords if k.arg}, n.lineno])
        elif isinstance(n, ast.Assign):
            for t in n.targets:
                if isinstance(t, ast.Attribute) and t.attr == "skinName" and not isSelf(t.value):
                    outside.append([value(n.value, {}), n.lineno, [f"set on {text(t.value)}"]])
        if isinstance(n, ast.ClassDef):
            methods = {m.name: methodOf(m) for m in n.body if isinstance(m, ast.FunctionDef)}
            attrs = {}
            for a in ast.walk(n):
                if isinstance(a, ast.Assign) and isinstance(a.value, (ast.Constant, ast.JoinedStr, ast.IfExp)):
                    for t in a.targets:
                        name = t.attr if isinstance(t, ast.Attribute) and isSelf(t.value) else t.id if isinstance(t, ast.Name) and a in n.body else None
                        if name and name != "skinName":
                            attrs.setdefault(name, []).append(value(a.value, {}))
            names, patterns, loose = widgetNames(n, True)
            embedded = any(isinstance(t, ast.Name) and t.id == "skin" or isinstance(t, ast.Attribute) and t.attr == "skin" and isSelf(t.value)
                           for a in ast.walk(n) if isinstance(a, ast.Assign) for t in a.targets)
            mandatory = next((loopValues(k.value) for c in ast.walk(n) if isinstance(c, ast.Call) for k in c.keywords if k.arg == "mandatoryWidgets" and loopValues(k.value)), [])
            classes.append({"name": n.name, "mandatory": mandatory, "line": n.lineno, "bases": [lastName(b) for b in n.bases if lastName(b)], "widgets": names, "patterns": patterns,
                            "loose": loose, "embedded": embedded, "attrs": {k: v for k, v in attrs.items() if len(v) < 5},
                            "init": methods.get("__init__"), "methods": {k: m for k, m in methods.items() if k != "__init__" and hasSet(m["events"])}})
    helpers, patterns, _loose = widgetNames(tree, False)
    patched = set()
    for f in freeFunctions(tree):
        if f.args.args and f.args.args[0].arg == "self":
            names, more, _loose = widgetNames(f, True)
            helpers.update(names)
            patterns += more
            outside += [[v, line, [f"in {f.name}()", *conditions]] for v, line, conditions in sets(methodOf(f)["events"])]
        patched.update(t.value.id for n in ast.walk(f) if isinstance(n, ast.Assign) for t in n.targets
                       if isinstance(t, ast.Attribute) and isinstance(t.value, ast.Name) and t.attr == "__init__")    # Screen.__init__ = init
    consts = {t.id: value(n.value, {}) for n in tree.body if isinstance(n, ast.Assign) for t in n.targets
              if isinstance(t, ast.Name) and t.id.isupper() and isinstance(n.value, (ast.Constant, ast.List, ast.Tuple))}
    return {"classes": classes, "strings": strings, "imports": sorted(imports), "opens": opens, "outside": outside, "helpers": helpers, "helperpatterns": patterns,
            "patched": sorted(patched), "consts": {k: v for k, v in consts.items() if v != ["unk"]}}


def readCompiled(data):
    """the names in a .pyc (also of another version of python): the short ASCII strings of marshal, a type byte, the length and the text"""
    strings = {}
    for m in re.finditer(rb"[zZ\xfa\xda](.)", data, re.S):
        size = m.group(1)[0]
        piece = data[m.end():m.end() + size]
        if 2 < size <= 60 and len(piece) == size and re.fullmatch(rb"[\w .:/+-]+", piece):
            strings.setdefault(piece.decode(), 0)
    return {"compiled": True, "strings": strings}


def readFile(path):
    try:
        with open(path, "rb") as f:
            data = f.read()
    except OSError as e:
        return {"error": str(e)}
    if path.endswith(".pyc"):
        return readCompiled(data)
    try:
        return readPython(data.decode("utf-8", errors="replace").lstrip("\ufeff"))
    except (SyntaxError, ValueError, RecursionError) as e:    # python 2, or broken: the names are still of use
        found = re.findall(r"[\"']([\w .:/+-]{3,60})[\"']", data.decode("utf-8", errors="replace"))
        return {"error": f"not read as Python 3 ({e.__class__.__name__})", "compiled": True, "strings": dict.fromkeys(found, 0)}


def readFiles(paths):
    return [readFile(p) for p in paths]


# ------------------------------------------------------------------------------------------------------ finding the files

def listFiles(root, endings):
    """path -> (size, time) of the files below a directory; the directories are listed several at a time, a share is slow"""
    found, todo = {}, [root]

    def one(d):
        files, dirs = [], []
        try:
            for e in os.scandir(d):
                if e.is_dir(follow_symlinks=False):
                    if e.name not in SKIPPED_DIRS:
                        dirs.append(e.path)
                elif e.name.endswith(endings):
                    st = e.stat()
                    files.append((e.path.replace("\\", "/"), (st.st_size, st.st_mtime_ns)))
        except OSError:
            pass
        return files, dirs
    with concurrent.futures.ThreadPoolExecutor(24) as pool:
        while todo:
            results, todo = list(pool.map(one, todo)), []
            for files, dirs in results:
                found.update(files)
                todo += dirs
    return found


def posix(path):
    return os.path.abspath(path).replace("\\", "/")


def boxPlugins(dev):
    """the plugins of the box, if the working tree lies on its disk (/git/dev next to /usr)"""
    path = os.path.join(dev, "..", "..", "usr", "lib", "enigma2", "python", "Plugins")
    return posix(path) if os.path.isdir(path) else None


class Code:
    """all files with what was read in them: label -> data; the label is the place as it is shown"""

    def __init__(self, dev=DEV, enigma2=None, box="auto"):
        self.dev = posix(dev)
        self.enigma2 = posix(enigma2) if enigma2 else self.dev + "/enigma2"
        if os.path.isdir(self.enigma2 + "/lib/python"):
            self.python, self.data = self.enigma2 + "/lib/python", self.enigma2 + "/data"
        else:
            self.python, self.data = self.enigma2, self.enigma2
        self.box = boxPlugins(self.dev) if box == "auto" else posix(box) if box else None
        self.files = {}
        self.errors = []
        self.domains = sorted(e.name for e in os.scandir(self.dev) if e.is_dir() and os.path.isdir(os.path.join(e.path, "src")) and e.name not in {"enigma2", "SkinMosaic"})
        self.replacing = {d for d in self.domains if any(os.path.isdir(f"{self.dev}/{d}/src/{r}") for r in REPLACED_DIRS)}
        self.load()

    def load(self):
        jobs = [(self.python, (".py",), "enigma2/")] + [(f"{self.dev}/{d}/src", (".py",), f"{d}/") for d in self.domains]
        if self.box:
            jobs.append((self.box, (".py", ".pyc"), "box:"))
        with concurrent.futures.ThreadPoolExecutor(len(jobs)) as pool:
            listed = list(pool.map(lambda j: listFiles(j[0], j[1]), jobs))
        wanted = {}
        for (root, _ends, label), found in zip(jobs, listed):
            for path, stamp in found.items():
                rel = path[len(root) + 1:]
                if label == "box:":
                    parts = rel.split("/")
                    if len(parts) > 1 and parts[1] in self.domains or rel.endswith(".pyc") and (path[:-1] in found or os.path.basename(rel) == "__init__.pyc"):
                        continue    # a plugin of the working tree, or a .pyc beside its .py
                    if "enigma2/Plugins/" + re.sub(r"c$", "", rel) in wanted:
                        continue    # a plugin of enigma2 itself
                wanted[label + rel] = (path, stamp)
        with open(os.path.abspath(__file__), "rb") as f:
            version = hashlib.md5(f.read()).hexdigest()
        cachefile = os.path.join(tempfile.gettempdir(), "ymlusers-cache.pickle")
        cache = {}
        try:
            with open(cachefile, "rb") as f:
                stored = pickle.load(f)
            if stored.get("version") == version:
                cache = stored["files"]
        except (OSError, pickle.PickleError, EOFError, AttributeError, KeyError, ValueError):
            pass
        new = [(path, stamp) for path, stamp in wanted.values() if path not in cache or cache[path][0] != stamp]
        if new:
            self.readNew(new, cache)
            part = f"{cachefile}.{os.getpid()}"
            with open(part, "wb") as f:
                pickle.dump({"version": version, "files": cache if len(cache) < 8000 else {p: cache[p] for p, _s in wanted.values()}}, f)
            try:
                os.replace(part, cachefile)
            except OSError:    # another run has it open
                os.remove(part)
        for label, (path, _stamp) in wanted.items():
            data = self.files[label] = cache[path][1]
            if "error" in data:
                self.errors.append(f"{label}: {data['error']}")

    @staticmethod
    def readNew(new, cache):
        paths = [p for p, _s in new]
        if len(paths) < 60:
            with concurrent.futures.ThreadPoolExecutor(8) as pool:
                results = list(pool.map(readFile, paths))
        else:
            size = 25
            chunks = [paths[i:i + size] for i in range(0, len(paths), size)]
            with concurrent.futures.ProcessPoolExecutor(min(8, os.cpu_count() or 2)) as pool:
                results = [r for chunk in pool.map(readFiles, chunks) for r in chunk]
        for (path, stamp), data in zip(new, results):
            cache[path] = (stamp, data)

    def view(self, domain):
        """the files as they are on a box with this plugin: its own ones in place of those of enigma2, no other plugin that replaces files"""
        others = self.replacing - {domain}
        replaced = {f"enigma2/{label[len(domain) + 1:]}" for label in self.files if domain and label.startswith(domain + "/")} if domain in self.replacing else set()
        return {label: data for label, data in self.files.items() if label not in replaced and label.split("/")[0] not in others}

    def xmlNames(self):
        """the keys of the setups and menus, and the names of the steps of the wizards"""
        names = set()
        for root in [self.data] + [f"{self.dev}/{d}/src" for d in self.domains]:
            if not os.path.isdir(root):
                continue
            for e in os.scandir(root):
                if e.name.endswith(".xml") and e.is_file():
                    with open(e.path, encoding="utf-8", errors="replace") as f:
                        names.update(re.findall(r'\b(?:key|menuID|entryID|id|name)="([^"]+)"', f.read()))
        return names


# ---------------------------------------------------------------------------------------------------- what a class asks for

class Users:
    def __init__(self, code, domain):
        self.domain = domain
        self.files = code.view(domain)
        self.known = code.xmlNames()
        self.classes = {}    # name -> [(label, class), ...]
        self.named, self.compiled = {}, {}    # text -> places
        self.opened, self.outside = {}, []
        self.modules, self.patches = {}, {}
        for label, data in self.files.items():
            target = self.compiled if data.get("compiled") else self.named
            for s, line in data.get("strings", {}).items():
                target.setdefault(s, []).append(f"{label}:{line}" if line else label)
            self.modules.setdefault(os.path.basename(label).split(".")[0], []).append(label)
            for c in data.get("classes", ()):
                self.classes.setdefault(c["name"], []).append((label, c))
            for name, args, keywords, line in data.get("opens", ()):
                self.opened.setdefault(name, []).append((label, line, args, keywords))
            self.outside += [(label, line, tree, what) for tree, line, what in data.get("outside", ())]
            for c in data.get("patched", ()):    # the __init__ of a class of enigma2 is replaced: what the file puts into a screen is in all of them
                self.patches.setdefault(c, []).append(label)
        self.known.update(self.named)
        self.known.update(self.compiled)
        self.screenclass = {}
        self.asked = {}    # name of a screen -> [request, ...]
        self.patterns = []    # (regular expression, request)
        self.requests = {}    # (label, class) -> [request, ...]
        self.evaluate()

    # the classes

    def find(self, name, label):
        """the class a name means in a file: the one of the same file, of the same plugin, of Common, of enigma2, any"""
        found = self.classes.get(name, ())
        if len(found) < 2:
            return found[0] if found else None
        top = label.split("/")[0]
        imports = self.files[label].get("imports", ())

        def rank(item):
            lb = item[0]
            return (lb != label, os.path.basename(lb).split(".")[0] not in imports, lb.split("/")[0] != top, not lb.startswith("Common/"), not lb.startswith("enigma2/"), lb)
        return min(found, key=rank)

    def bases(self, label, cls):
        """the classes a class is made of: itself and its bases, as they are searched"""
        out, todo, seen = [], [(label, cls)], set()
        while todo:
            lb, c = todo.pop(0)
            if (lb, c["name"]) in seen:
                continue
            seen.add((lb, c["name"]))
            out.append((lb, c))
            todo = [b for b in (self.find(n, lb) for n in c["bases"] if n != c["name"] or lb != label) if b] + todo
        return out

    def isScreen(self, label, cls):
        key = (label, cls["name"], cls["line"])
        if key not in self.screenclass:
            self.screenclass[key] = any(c["name"] in ROOTS and lb.startswith("enigma2/") or ROOTS & set(c["bases"]) for lb, c in self.bases(label, cls))
        return self.screenclass[key]

    # the value of skinName: a state is (names, conditions); a name is a regular expression (a fixed one is an escaped text), None is not known

    def names(self, tree, state, env, chain, depth=0):
        """[(list of names, conditions)] a tree can be"""
        kind = tree[0]
        if depth > 12:
            return [([None], ())]
        if kind == "lit":
            return [([re.escape(tree[1])] if tree[1] else [], ())]
        if kind == "self":
            return [(list(state[0]), ())]
        if kind == "class":
            return [([re.escape(chain[0][1]["name"])], ())]
        if kind == "var":
            return env.get(tree[1], [([None], ())])
        if kind == "const":
            label = chain[0][0]
            places = [label] + [lb for i in self.files[label].get("imports", ()) for lb in self.modules.get(i, ()) if lb.split("/")[0] in {label.split("/")[0], "Common", "enigma2"}]
            found = next((self.files[lb]["consts"][tree[1]] for lb in places if tree[1] in self.files[lb].get("consts", ())), None)
            return self.names(found, state, env, chain, depth + 1) if found else [([None], ())]
        if kind == "attr":
            found = next((c["attrs"][tree[1]] for _lb, c in chain if tree[1] in c["attrs"]), None)
            return [r for t in found for r in self.names(t, state, env, chain, depth + 1)][:6] if found else [([None], ())]
        if kind == "alt":
            return [(n, ((cond,) if cond else ()) + cs) for cond, t in tree[1] for n, cs in self.names(t, state, env, chain, depth + 1)][:12]
        if kind in {"list", "cat"}:
            parts = [self.names(t, state, env, chain, depth + 1) for t in (tree[1] if kind == "list" else tree[1:])]
            return [(sum((list(p[0]) for p in combo), []), sum((p[1] for p in combo), ())) for combo in list(product(*parts))[:MAX_STATES]]
        if kind == "str":
            parts = [self.names(t, state, env, chain, depth + 1) for t in tree[1]]
            out = []
            for combo in list(product(*parts))[:MAX_STATES]:
                name = "".join((p[0][0] or ANY) if len(p[0]) == 1 else ("" if not p[0] else ANY) for p in combo)
                out.append(([name if name.replace(ANY, "") else None], sum((p[1] for p in combo), ())))
            return out
        return [([None], ())]

    def bind(self, method, args, keywords, state, env, chain):
        """the parameters of a method for the arguments of a call"""
        bound = {}
        for name, tree in method["defaults"].items():
            bound[name] = self.names(tree, state, {}, chain)
        for name, tree in list(zip(method["params"], args)) + list(keywords.items()):
            bound[name] = self.names(tree, state, env, chain)
        return bound

    def run(self, events, states, env, chain, at, depth=0):
        """the states after the events; at is the place in chain of the class whose method it is"""
        for e in events:
            if e[0] == "set":
                new = []
                for s in states:
                    new += [(tuple(n), s[1] + cs) for n, cs in self.names(e[1], s, env, chain)]
                states = merge(new)
            elif e[0] == "if":
                yes = self.run(e[2], [(n, c + (e[1],)) for n, c in states], env, chain, at, depth)
                no = self.run(e[3], [(n, c + (f"not ({e[1]})",)) for n, c in states], env, chain, at, depth)
                before = {n for n, _c in states}
                if {n for n, _c in yes} == before == {n for n, _c in no}:
                    continue
                states = merge(yes + no)
            elif e[0] == "init" and depth < 14:
                states = self.init(e[1], e[2], e[3], states, env, chain, at, depth + 1)
            elif e[0] == "call" and depth < 14:
                method = next((c["methods"][e[1]] for _lb, c in chain if e[1] in c["methods"]), None)
                if method:
                    self.called.add(e[1])
                    states = self.run(method["events"], states, self.bind(method, [], {}, (), env, chain), chain, at, depth + 1)
        return states

    def init(self, base, args, keywords, states, env, chain, at, depth):
        """the __init__ of a base (of the next class that has one, without a name: super())"""
        rest = range(at + 1, len(chain))
        for i in rest:
            lb, c = chain[i]
            if base and c["name"] != base:
                continue
            if c["name"] in ROOTS and lb.startswith("enigma2/"):
                return [((re.escape(chain[0][1]["name"]),), ())]
            if c["init"]:
                return self.run(c["init"]["events"], states, self.bind(c["init"], args, keywords, (), env, chain), chain, i, depth)
            if base:    # it has none: the one it inherits
                return self.init("", args, keywords, states, env, chain, i, depth)
        if base in ROOTS or not base:
            return [((re.escape(chain[0][1]["name"]),), ())]
        return states

    def askedBy(self, label, cls, args=(), keywords=None):
        """[(names, conditions)] of a class, opened with these arguments"""
        chain = self.bases(label, cls)
        self.called = set()
        states = [((re.escape(cls["name"]),), ())]
        for i, (lb, c) in enumerate(chain):
            if c["name"] in ROOTS and lb.startswith("enigma2/"):
                break
            if c["init"]:
                method = c["init"]
                states = self.run(method["events"], states, self.bind(method, list(args), keywords or {}, (), {}, chain), chain, i)
                break
        later = []
        for name, method in {n: m for _lb, c in reversed(chain) for n, m in c["methods"].items()}.items():
            if name not in self.called:
                for s in self.run(method["events"], states, {}, chain, 0):
                    if s[0] not in {n for n, _c in states}:
                        later.append((s[0], (f"in {name}()",) + s[1]))
        return merge(states + later)

    def evaluate(self):
        for name, found in self.classes.items():
            for label, cls in found:
                if not self.isScreen(label, cls) or name in ROOTS and label.startswith("enigma2/"):
                    continue
                calls = [o for o in self.opened.get(name, ()) if self.find(name, o[0]) == (label, cls)]
                place = f"{label}:{cls['line']}"
                requests = self.requests[(label, name)] = []
                seen = set()
                for names, conditions in self.askedBy(label, cls):
                    requests.append({"class": name, "place": place, "names": names, "conditions": conditions, "opened": ""})
                    seen.add(names)
                for lb, line, args, keywords in calls:
                    fixed = [a for a in list(args) + list(keywords.values()) if a[0] in {"lit", "list", "str", "alt"}]
                    if not fixed:
                        continue
                    for names, conditions in self.askedBy(label, cls, [["unk"]] + list(args), keywords):    # the first one is the session
                        if names not in seen:
                            seen.add(names)
                            requests.append({"class": name, "place": place, "names": names, "conditions": conditions, "opened": f"{lb}:{line}"})
                for r in requests:
                    self.ask(r, label, cls)
        for label, line, tree, what in self.outside:
            for names, conditions in self.names(tree, ((), ()), {}, [(label, {"name": "?", "attrs": {}})]):
                self.ask({"class": "", "place": f"{label}:{line}", "names": tuple(names), "conditions": tuple(what) + conditions, "opened": ""}, None, None)

    def ask(self, request, label, cls):
        request["owner"] = (label, cls)
        for n in request["names"]:
            if n is None or n == ANY:
                continue
            if ANY in n:
                self.patterns.append((re.compile(n), request))
            else:
                self.asked.setdefault(plain(n), []).append(request)

    # the widgets

    def provided(self, label, cls):
        """the widgets of a class: names, patterns, and whether there are some whose name is not known"""
        names, patterns, loose, files = set(), [], False, []
        for lb, c in self.bases(label, cls):
            names.update(c["widgets"])
            patterns += c["patterns"]
            loose = loose or c["loose"]
            files.append(lb)
        for c in {c["name"] for _lb, c in self.bases(label, cls)} | {b for _lb, c in self.bases(label, cls) for b in c["bases"]}:
            files += [lb for lb in self.patches.get(c, ()) if lb not in files]
        near = set(files)
        for _step in range(2):    # what a helper module puts into the screen it is given (screen["x"] = ...)
            near |= {lb for f in near for i in self.files[f].get("imports", ()) for lb in self.modules.get(i, ()) if lb.split("/")[0] in {f.split("/")[0], "Common", "enigma2"}}
        helpers = set()
        for lb in near:
            helpers.update(self.files[lb].get("helpers", ()))
            patterns += self.files[lb].get("helperpatterns", ())
        return {"names": names, "helpers": helpers, "patterns": [re.compile(p) for p in set(patterns)], "loose": loose,
                "strings": {s for f in files for s in self.files[f]["strings"]} if loose else set()}


def merge(states):
    """a state only once, with the shortest conditions; a name list that comes with a condition and with its opposite needs none"""
    best = {}
    for names, conditions in states:
        conditions = tuple(dict.fromkeys(conditions))
        have = best.get(names)
        if have is None:
            best[names] = conditions
        else:
            best[names] = tuple(c for c in have if c in conditions)
    return list(best.items())[:MAX_STATES]


# ------------------------------------------------------------------------------------------------------- the screens of a skin

def readable(names):
    return ", ".join("?" if n is None else plain(n.replace(ANY, "*")) for n in names)


def screenUsers(users, screens, others=()):
    """name -> {"status", "requests", "note"} for the screens of a skin (others: those of the main skin a plugin is used with). Status:
    used, pattern (the name is put together), summary, panel (a template of other screens), behind (a fallback: another screen always comes first),
    named (the text occurs in the code), compiled (it occurs in a .pyc), none"""
    have = set(screens) | set(others)
    panels = {p.get("name") for s in screens.values() for p in s.iter("panel") if p.get("name")}
    out = {}

    def shown(request, name):
        """True if the screen is the first of the names the skin has"""
        for n in request["names"]:
            if n is not None and ANY not in n:
                if plain(n) == name:
                    return True
                if plain(n) in have:
                    return False
        return True

    def direct(name):
        requests = users.asked.get(name, [])
        if requests:
            first = [r for r in requests if shown(r, name)]
            return ("used", first + [r for r in requests if r not in first]) if first else ("behind", requests)
        found = []
        for pattern, request in users.patterns:
            m = pattern.fullmatch(name)
            if m and all(g in users.known for g in m.groups()):
                found.append(request)
        return ("pattern", found) if found else ("none", [])

    for name in screens:
        status, requests = direct(name)
        note = ""
        if status == "behind":
            first = {next(plain(n) for n in r["names"] if n and ANY not in n and plain(n) in have) for r in requests}
            note = "always behind " + ", ".join(sorted(first))
        elif status == "none":
            base = name[:-len("Summary")] if name.endswith("Summary") else ""
            if base and direct(base)[0] in {"used", "pattern", "behind"}:
                status, requests = "summary", direct(base)[1]
                note = f"the summary of {base}"
            elif name in panels:
                status, note = "panel", "a template of other screens"
            else:
                places = users.named.get(name, [])
                compiled = users.compiled.get(name, ())
                own = [r for (_lb, c), rs in users.requests.items() if c == name for r in rs]
                if places:
                    status, note = "named", "the name occurs in " + ", ".join(places[:3]) + (f" and {len(places) - 3} more" if len(places) > 3 else "")
                elif compiled:
                    status, note = "compiled", "named in compiled code: " + ", ".join(compiled[:3]) + (f" and {len(compiled) - 3} more" if len(compiled) > 3 else "")
                if own:
                    note = f"the class {name} ({own[0]['place']}) asks for " + " or for ".join(dict.fromkeys(readable(r["names"]) for r in own)) + (f"; {note}" if note else "")
        out[name] = {"status": status, "requests": requests, "note": note}
    return out


def shortMark(element):
    return os.path.basename((element.get("_src") or "").replace("\\", "/"))


def unknownWidgets(users, screens, used):
    """[(screen, widget, source mark, classes)]: widgets that none of the classes of the screen provides"""
    out = []
    cache = {}
    for name, screen in screens.items():
        info = used[name]
        owners = {}
        for r in info["requests"]:
            if info["status"] in {"used", "pattern"} and r["owner"][1]:
                owners[(r["owner"][0], r["class"])] = r["owner"]
        if not owners:
            continue
        have = []
        for key, owner in owners.items():
            if key not in cache:
                cache[key] = users.provided(*owner)
            have.append(cache[key])
        missing = {}
        for w in screen.iter("widget"):
            widget = w.get("name") or w.get("source") or ""
            if not widget or w.get("conditional") or w.get("objectTypes") or w.get("objectTypesInverted") or widget.startswith(("global.", "session.", "parent.", "config.")) or w.get("source") and "." in widget:
                continue
            if not any(widget in h["names"] or widget in h["helpers"] or widget in h["strings"] or any(p.fullmatch(widget) for p in h["patterns"]) for h in have):
                missing.setdefault(widget, shortMark(w))
        out += [(name, widget, mark, [f"{c} ({o[0]})" for (_lb, c), o in owners.items()]) for widget, mark in missing.items()]
    return out


def lackingWidgets(users, screens, used):
    """[(screen, widgets, class)]: screens without a widget the class insists on (mandatoryWidgets): enigma2 rejects them"""
    out = []
    for name, screen in screens.items():
        have = {n for w in screen.iter("widget") for n in [w.get("name"), w.get("source")] + (w.get("connection") or "").split(",")}    # as findWidgets of skin.py
        for label, cls in {(r["owner"][0], r["class"]): r["owner"] for r in used[name]["requests"] if used[name]["status"] in {"used", "pattern"} and r["owner"][1]}.values():
            mandatory = next((c["mandatory"] for _lb, c in users.bases(label, cls) if c["mandatory"]), [])
            lacking = [w for w in mandatory if w not in have]
            if lacking:
                out.append((name, lacking, f"{cls['name']} ({label})"))
    return out


def classesWithoutScreen(users, have):
    """screen classes of the plugin itself whose names neither its skin nor the main skin has, and that bring no screen of their own"""
    out = []
    chosen = [item for found in users.classes.values() for item in found]
    for (label, name), requests in sorted(users.requests.items()):
        if not label.startswith(f"{users.domain}/"):
            continue
        chain = users.bases(label, next(c for lb, c in users.classes[name] if lb == label))
        if any(c["embedded"] for lb, c in chain if not (c["name"] in ROOTS or c["name"] == "ScreenSummary")):
            continue
        if name not in users.opened and any(name in c["bases"] for lb, c in chosen if lb.split("/")[0] in {users.domain, "Common"}):
            continue    # the base of other classes, it is not opened itself
        if any(any(c["name"] == "ScreenSummary" for _lb, c in chain) or any(n is None or ANY in n or plain(n) in have for n in r["names"]) for r in requests):
            continue
        out.append((name, requests[0]["place"], " or ".join(dict.fromkeys(readable(r["names"]) for r in requests))))
    return out


# ------------------------------------------------------------------------------------------------------------------ output

def conditionText(request):
    return "when " + " and ".join(request["conditions"]) if request["conditions"] else "always"


def describe(users, name, screen, info):
    """all about one screen, as lines"""
    lines = [f"{name}: {STATUS[info['status']]}" + (f" ({info['note']})" if info["note"] else "")]
    for r in info["requests"][:12]:
        lines.append(f"  {r['class'] or 'code'}  {r['place']}  {conditionText(r)}")
        if len(r["names"]) > 1 or info["status"] in {"pattern", "summary"}:
            lines.append(f"      names: {readable(r['names'])}")
        places = [r["opened"]] if r["opened"] else [f"{lb}:{line}" for lb, line, _a, _k in users.opened.get(r["class"], ())]
        if places:
            lines.append("      opened in " + ", ".join(places[:4]) + (f" and {len(places) - 4} more" if len(places) > 4 else ""))
    if len(info["requests"]) > 12:
        lines.append(f"  and {len(info['requests']) - 12} more")
    used = sorted({w.get("name") or w.get("source") for w in screen.iter("widget") if w.get("name") or w.get("source")})
    for key, owner in {(r["owner"][0], r["class"]): r["owner"] for r in info["requests"] if r["owner"][1]}.items():
        have = users.provided(*owner)
        spare = sorted(n for n in have["names"] if n not in used and n not in {"Title", "ScreenPath", "title"})
        lines.append(f"  widgets of {key[1]}: " + ", ".join(sorted(have["names"])) + ("".join(f", {plain(p.pattern.replace(ANY, '*'))}" for p in have["patterns"][:6] if p.pattern in
                     {x for _lb, c in users.bases(*owner) for x in c["patterns"]})) + (", and some with a computed name" if have["loose"] else ""))
        if spare:
            lines.append("      not in the screen: " + ", ".join(spare))
    lines.append("  in the screen: " + ", ".join(used))
    return lines


STATUS = {"used": "used", "pattern": "used (the name is put together)", "summary": "used", "panel": "used", "behind": "only a fallback", "named": "no class asks for it",
          "compiled": "no source of its class", "none": "no code asks for it"}


def writeList(path, title, users, screens, used, unknown):
    if path.endswith(".json"):
        data = {}
        for name, info in used.items():
            data[name] = {"status": info["status"], "note": info["note"], "users": [
                {"class": r["class"], "place": r["place"], "when": " and ".join(r["conditions"]), "names": [None if n is None else plain(n.replace(ANY, "*")) for n in r["names"]],
                 "opened": [r["opened"]] if r["opened"] else [f"{lb}:{line}" for lb, line, _a, _k in users.opened.get(r["class"], ())],
                 "widgets": sorted(users.provided(*r["owner"])["names"]) if r["owner"][1] else []} for r in info["requests"]],
                "unknown": sorted(w for s, w, _m, _c in unknown if s == name)}
        content = json.dumps(data, indent=1, ensure_ascii=False) + "\n"
    else:
        lines = [f"# Who uses the screens of {title}", "", "Written by `ymlusers` from the code; do not edit.", ""]
        for name in sorted(screens):
            lines += ["## " + name, "", "```"] + describe(users, name, screens[name], used[name])
            bad = [w for s, w, _m, _c in unknown if s == name]
            lines += (["  no class provides: " + ", ".join(bad)] if bad else []) + ["```", ""]
        content = "\n".join(lines)
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(content)


def locate(path):
    """(skin.yml or compiled XML, the name of the plugin it belongs to or None) for a plugin, a skin directory or a file"""
    path = posix(path)
    if os.path.isdir(path):
        for candidate in (path + "/skin.yml", path + "/src/skin/default/skin.yml", path + "/src/skin/default/skin.xml", path + "/skin.xml"):
            if os.path.isfile(candidate):
                path = candidate
                break
    if not os.path.isfile(path):
        sys.exit(f"ymlusers: no skin at '{path}'")
    m = re.search(r"/([^/]+)/src/skin/", path)
    return path, m.group(1) if m else None


def mainScreens(dev, domain):
    """the names of the screens of the main skins, from their sources: a plugin may leave a screen to them"""
    names = set()
    for d in sorted(os.listdir(dev)):
        skindir = os.path.join(dev, d, "src", "skin", "default")
        if d != domain and d.endswith("SkinCockpit") and os.path.isdir(skindir):
            names.update(f[len("screen_"):-4] for f in os.listdir(skindir) if f.startswith("screen_") and f.endswith(".yml"))
    return names


def parseArgs(argv):
    p = argparse.ArgumentParser(prog="ymlusers", description="Which code uses the screens of a skin.")
    p.add_argument("skin", help="a plugin directory, the directory of a skin, its skin.yml, or a compiled skin.xml")
    p.add_argument("screens", nargs="*", metavar="screen", help="print all about these screens (default: the findings of the skin)")
    p.add_argument("-o", dest="out", metavar="FILE", help="write the list of all screens to a .md or .json file")
    p.add_argument("--domain", help="the plugin the skin belongs to (default: from the path)")
    p.add_argument("--dev", default=DEV, help="the directory of the plugins (default: where SkinMosaic is)")
    p.add_argument("--enigma2", help="the sources of enigma2 (default: enigma2 in the directory of the plugins)")
    p.add_argument("--box", default="auto", help="the Plugins directory of a box, for the other plugins (default: usr/lib/enigma2/python/Plugins beside git)")
    p.add_argument("--no-box", dest="box", action="store_const", const=None, help="do not read the plugins of the box")
    return p.parse_args(argv)


def main(argv):
    args = parseArgs(argv)
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    path, domain = locate(args.skin)
    domain = args.domain or domain
    xmlfile = None
    if path.endswith(".yml"):
        import ymlrender    # pylint: disable=import-outside-toplevel    # needs Pillow, a compiled XML does not
        skindir = os.path.dirname(path)
        plugin = "%PLUGIN%"    # a screen can have the name of its plugin, the build puts it in (ymlcompile)
        skin, xmlfile = ymlrender.build(path, [] if domain in args.screens else args.screens, ymlrender.findCommonDir(skindir), [skindir])
        screens = {domain if domain and n == plugin else n: s for n, s in skin.screens.items()}
        os.remove(xmlfile)
        if args.screens:
            screens = {n: s for n, s in screens.items() if n in args.screens}
    else:
        screens = {s.get("name"): s for s in ET.parse(path).getroot().findall("screen") if s.get("name")}
        if args.screens:
            screens = {n: s for n, s in screens.items() if n in args.screens}
    code = Code(args.dev, args.enigma2, args.box)
    users = Users(code, domain)
    names = mainScreens(code.dev, domain) if domain and not domain.endswith("SkinCockpit") else set()
    if args.screens and path.endswith(".yml"):    # only some are compiled, but which ones the skin has decides which name is taken
        names |= {f[len("screen_"):-4] for f in os.listdir(os.path.dirname(path)) if f.startswith("screen_") and f.endswith(".yml")}
    used = screenUsers(users, screens, names)
    unknown = unknownWidgets(users, screens, used)
    if args.out:
        writeList(args.out, domain or path, users, screens, used, unknown)
        print(f"ymlusers: {args.out} ({len(screens)} screens)")
    if args.screens:
        for name in args.screens:
            if name not in screens:
                print(f"{name}: not in the skin" + (f"; asked for by {', '.join(r['class'] + ' ' + r['place'] for r in users.asked[name][:5])}" if name in users.asked else ""))
                continue
            print("\n".join(describe(users, name, screens[name], used[name])))
            for _s, widget, mark, _c in (u for u in unknown if u[0] == name):
                print(f"  no class provides the widget {widget}" + (f"   [{mark}]" if mark else ""))
        return 0
    printFindings(users, code, screens, used, unknown, set(screens) | names, domain)
    return 0


def printFindings(users, code, screens, used, unknown, have, domain):
    for status, title in (("none", "no code asks for"), ("behind", "only a fallback, the class takes another screen of the skin first"),
                          ("named", "no class asks for, but the name occurs in the code"), ("compiled", "only named in compiled code")):
        found = [n for n in sorted(screens) if used[n]["status"] == status]
        if found:
            print(f"{title} ({len(found)}):")
            for n in found:
                print(f"  {n:<34} {used[n]['note']}".rstrip())
    if unknown:
        print(f"widgets that no class of the screen provides ({len(unknown)}):")
        for name, widget, mark, classes in unknown:
            print(f"  {name:<34} {widget:<26} {', '.join(classes[:2])}" + (f"   [{mark}]" if mark else ""))
    lacking = lackingWidgets(users, screens, used)
    if lacking:
        print(f"screens that a class rejects, a mandatory widget is missing ({len(lacking)}):")
        for name, widgets, cls in lacking:
            print(f"  {name:<34} {', '.join(widgets):<26} {cls}")
    without = classesWithoutScreen(users, have) if domain else []
    if without:
        print(f"screen classes of {domain} without a screen ({len(without)}):")
        for name, place, names in without:
            print(f"  {name:<34} {place}  asks for {names}")
    counts = {s: sum(1 for i in used.values() if i["status"] == s) for s in STATUS}
    compiled = sum(1 for d in users.files.values() if d.get("compiled"))
    print(f"ymlusers: {len(screens)} screens: {counts['used'] + counts['pattern'] + counts['summary'] + counts['panel']} used, {counts['behind']} only a fallback, {counts['named']} only named, "
          f"{counts['compiled']} only in compiled code, {counts['none']} without a user; {len(unknown)} unknown widgets; read {len(users.files) - compiled} sources and {compiled} compiled files"
          + ("" if code.box else ", no box"))


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
