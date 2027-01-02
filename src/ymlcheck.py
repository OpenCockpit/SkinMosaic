#!/usr/bin/env python3
# Copyright (C) 2018-2027 by xcentaurix
# License: GNU General Public License v3.0
"""
ymlcheck - all checks of a Mosaic skin in one command, with one result

    ymlcheck.py <domain> [<domain> ...] | all  [--rev REV] [--changes] [--no-render] [--no-users] [-v] [--dev DIR]

The skin is compiled as it is now and as it was in a git revision (default HEAD), both in the temp directory: neither
dev nor rel is changed. What the checks read is copied to the temp directory first, later runs copy only what has changed: a share is slow. Every line of the result is a check:

(The revision is compiled with Common as it is in its HEAD; if that fails, the syntax has changed since, with Common and the compiler of that time.)

    compile     errors and warnings of the compiler
    twice       a widget that is twice in a screen: enigma2 takes the last one
    pictures    a picture or a font file that is named but not there, or has a blank in its name
    sources     files nothing reaches from skin.yml, a screen that includes a screen, a file that is the same as the one of Common;
                notes: identical parts, parameters and globals nothing uses
    old names   the docs, the tools, CLAUDE.md or a comment name a screen or a part that is no longer there
    lint        what ymlrender --lint finds: texts that do not fit, overlaps, contrast, unknown colors and fonts
    users       what ymlusers finds: widgets no class of the screen provides, screens a class rejects, screen classes without a screen, and new
                screens no code asks for; notes: the screens without a user that were there before
    <tool>      the checks in the tools directory of the skin: skinlint, lint_frame_offsets, skinfit, menuiconcheck (skinfit: for every skin)

A problem that was there in the revision as well is marked as "before"; what is new is listed first. Notes do not count as problems. Exit code: 0 without a
problem, 1 with one, 2 if the skin cannot be checked. --changes prints what has changed in the widgets of every screen, -v the notes and everything else
that is left out.
"""

import argparse
import collections
import concurrent.futures
import hashlib
import os
import pickle
import re
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

import ymlrender
import ymlusers

HERE = os.path.dirname(os.path.abspath(__file__))
DEV = os.path.dirname(os.path.dirname(HERE))
PICTURE = re.compile(r"[\w~./ %+-]+\.(?:png|svg|jpg|webp|gif)\b")
NAME = re.compile(r'"([\w-]+)(?:\.yml)?"')
COMMENT = re.compile(r"^\s*#.*$", re.M)
SHOWN = 12    # lines of a check without -v
TOOLS = ("skinlint.py", "lint_frame_offsets.py", "menuiconcheck.py")


class Check:
    """a line of the result: problems and notes, each a text; old has the keys of the problems that were there before"""

    def __init__(self, name):
        self.name = name
        self.problems, self.notes, self.old, self.info = [], [], set(), ""

    def problem(self, line, before=False):
        if line not in self.problems:
            self.problems.append(line)
            if before:
                self.old.add(line)


# --------------------------------------------------------------------------------------------------------- the local copy of the sources

def listSources(root, rules):
    """path below root -> (size, time) of the sources: rules(directory, entry) says whether a file is one, or a directory is searched"""
    found, todo = {}, [""]

    def one(rel):
        files, dirs = {}, []
        try:
            for e in os.scandir(os.path.join(root, rel)):
                path = f"{rel}/{e.name}" if rel else e.name
                if rules(rel, e):
                    if e.is_dir():
                        dirs.append(path)
                    else:
                        st = e.stat()
                        files[path] = (st.st_size, st.st_mtime_ns)
        except FileNotFoundError:
            pass
        return files, dirs
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        while todo:
            results, todo = list(pool.map(one, todo)), []
            for files, dirs in results:
                found.update(files)
                todo += dirs
    return found


def pluginRules(rel, e):
    """of a plugin: the sources of the skins, the code, the docs and the tools"""
    if e.is_dir():
        if rel == "":
            return e.name in {"src", "docs", "tools"}
        parts = rel.split("/")
        if parts[:2] == ["src", "skin"]:
            return len(parts) == 2 and e.name != "images"    # the sources of a skin are in its directory, below it are pictures
        return e.name not in {"__pycache__", "locale", "po", ".git", "tests", "node_modules"}
    return e.name.endswith((".py", ".md", ".allow")) or ymlrender.isSource(e.name) or rel == "src" and e.name.endswith(".xml")


def skinRules(rel, e):
    """of a plugin whose skin is checked: the pictures and fonts as well"""
    return rel.startswith("src/skin") and e.name != "__pycache__" or pluginRules(rel, e)


def enigmaRules(rel, e):
    """of enigma2: the code and the XML files of the menus and setups"""
    if e.is_dir():
        return rel == "" and e.name in {"lib", "data"} or rel == "lib" and e.name == "python" or rel.startswith("lib/") and e.name != "__pycache__"
    return e.name.endswith(".py") or rel == "data" and e.name.endswith(".xml")


def mirror(dev, domains, skins):
    """Keeps a copy of the sources of these plugins (and of enigma2) in the temp directory, with the pictures of the skins; returns its directory"""
    key = re.sub(r"\W+", "_", os.path.normcase(dev)).strip("_")
    dst = os.path.join(tempfile.gettempdir(), "ymlcheck-cache", key)
    os.makedirs(dst, exist_ok=True)
    state = os.path.join(dst, "state.pickle")
    try:
        with open(state, "rb") as f:
            have = pickle.load(f)
    except (OSError, EOFError, pickle.PickleError, ValueError):
        have = {}

    def copy(domain, rel, stamp):
        target = os.path.join(dst, domain, rel)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        part = f"{target}.{os.getpid()}"
        shutil.copyfile(os.path.join(dev, domain, rel), part)
        os.utime(part, ns=(stamp[1], stamp[1]))
        os.replace(part, target)

    def update(domain):
        known = have.get(domain, {})
        now = listSources(os.path.join(dev, domain), enigmaRules if domain == "enigma2" else skinRules if domain in skins else pluginRules)
        for rel in known.keys() - now.keys():
            if domain not in skins and rel.startswith("src/skin/") and not ymlrender.isSource(os.path.basename(rel)):
                now[rel] = known[rel]    # a picture that an earlier run has copied
            elif os.path.isfile(os.path.join(dst, domain, rel)):
                os.remove(os.path.join(dst, domain, rel))
        with concurrent.futures.ThreadPoolExecutor(8) as pool:
            list(pool.map(lambda rel: copy(domain, rel, now[rel]), [rel for rel, stamp in now.items() if known.get(rel) != stamp]))
        return domain, now
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        have.update(pool.map(update, domains))
    with open(f"{state}.{os.getpid()}", "wb") as f:
        pickle.dump(have, f)
    os.replace(f"{state}.{os.getpid()}", state)
    return ymlusers.posix(dst)


def runGit(where, *args, data=None):
    done = subprocess.run(["git", "-C", where] + list(args), input=data, capture_output=True, check=False)
    return done.stdout if done.returncode == 0 else None


def extract(repo, rev, paths, dst):
    """the sources (no pictures) below some directories of a repository as they were in a revision"""
    found = []
    for line in (runGit(repo, "ls-tree", "-r", "-z", rev, "--", *paths) or b"").decode("utf-8", "replace").split("\0"):
        if line:
            kind, name = line.split("\t", 1)
            if name.endswith((".py", ".allow", ".md")) or ymlrender.isSource(os.path.basename(name)):
                found.append((kind.split()[2], name))
    data = runGit(repo, "cat-file", "--batch", data="".join(f"{blob}\n" for blob, _n in found).encode()) if found else None
    if not data:
        return False
    data, at = bytes(data), 0
    for _blob, name in found:    # "<id> blob <size>", the content and a line end for each
        end = data.index(b"\n", at)
        size = int(data[at:end].split()[2])
        target = os.path.join(dst, name)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(target, "wb") as f:
            f.write(data[end + 1:end + 1 + size])
        at = end + size + 2
    return True


def revisionTree(dev, domain, sub, rev, work, then=False):
    """the sources of the skin in a revision, with the Common of its HEAD, or (then) with Common and the compiler as they were at the time of the
    revision: (skin.yml, the common directory, the short id, the directory of the compiler), or a text why there are none"""
    repo = os.path.join(dev, domain)
    found = runGit(repo, "log", "-1", "--format=%H %cI", rev, "--")
    if not found:
        why = subprocess.run(["git", "-C", repo, "rev-parse", "--verify", rev], capture_output=True, text=True, check=False).stderr.strip().splitlines()
        return f"no revision {rev}" + (f" ({why[0]})" if why else "")
    sha, date = found.decode().split()
    common = os.path.join(dev, "Common")
    shared = runGit(common, "rev-list", "-1", *([f"--before={date}"] if then else []), "HEAD") or b""
    base = os.path.join(work, "revisions", f"{sha[:10]}-{shared.decode().strip()[:10]}{'-then' if then else ''}")
    if not os.path.isfile(os.path.join(base, "complete")):
        shutil.rmtree(base, ignore_errors=True)
        if not extract(repo, sha, [sub, "tools", "docs", "CLAUDE.md", "README.md"], os.path.join(base, domain)):
            return f"{sub} is not in {rev}"
        if shared:
            extract(common, shared.decode().strip(), ["src/skin"], os.path.join(base, "Common"))
        mosaic = os.path.join(dev, "SkinMosaic")
        tool = runGit(mosaic, "rev-list", "-1", f"--before={date}", "HEAD") if then else None
        if tool:
            extract(mosaic, tool.decode().strip(), ["src"], os.path.join(base, "SkinMosaic"))
        with open(os.path.join(base, "complete"), "w", encoding="utf-8"):
            pass
    skinyml = os.path.join(base, domain, sub, "skin.yml")
    if not os.path.isfile(skinyml):
        return f"no skin.yml in {rev}"
    compiler = os.path.join(base, "SkinMosaic", "src")
    return skinyml, commonDir(os.path.join(base, "Common"), sub), sha[:7], compiler if os.path.isfile(os.path.join(compiler, "xmlinc.py")) else HERE


def commonDir(common, sub):
    variant = os.path.join(common, "src", "skin", os.path.basename(sub))
    return variant if os.path.isdir(variant) else os.path.join(common, "src", "skin")


def compiled(skinyml, commondir, work, domain, compiler=HERE):
    """(the compiled file, the messages) of a skin, or (None, the error)"""
    try:
        xmlfile, messages, _remap = ymlrender.compile(skinyml, [], commondir, work, compiler)
        with open(xmlfile, encoding="utf-8") as f:
            text = f.read()
        if "%PLUGIN%" in text:    # the name of the plugin, as ymlcompile puts it in
            with open(xmlfile, "w", encoding="utf-8", newline="\n") as f:
                f.write(text.replace("%PLUGIN%", domain))
        return xmlfile, [m.strip() for m in messages]
    except SystemExit as e:
        return None, [str(e)]


def compiledOnce(skinyml, commondir, work, domain, compiler):
    """the same for a revision: its sources do not change, so the result is kept as long as the compiler is the same"""
    stamp = hashlib.md5()
    for f in sorted(os.listdir(compiler)):
        if f.endswith(".py"):
            with open(os.path.join(compiler, f), "rb") as file:
                stamp.update(file.read())
    base = os.path.join(work, stamp.hexdigest()[:12])
    if not os.path.isfile(base + ".pickle"):
        xmlfile, messages = compiled(skinyml, commondir, work, domain, compiler)
        if xmlfile:
            os.replace(xmlfile, base + ".xml")
        with open(base + ".pickle", "wb") as f:
            pickle.dump((bool(xmlfile), messages), f)
    with open(base + ".pickle", "rb") as f:
        good, messages = pickle.load(f)
    return base + ".xml" if good else None, messages


def parsed(xmlfile):
    """(the screens, all that is no screen) of a compiled skin"""
    root = ET.parse(xmlfile).getroot()
    return {s.get("name"): s for s in root.findall("screen") if s.get("name")}, [e for e in root if e.tag != "screen"]


def mark(element):
    where = ymlrender.shortMark(element)
    return f"   [{where}]" if where else ""


def content(element):
    """an element as a value to compare: without the marks, the order of its attributes and the white space around its text"""
    return (element.tag, tuple(sorted((k, v) for k, v in element.attrib.items() if k != ymlrender.MARK)), " ".join((element.text or "").split()), tuple(content(e) for e in element))


def describeChanges(before, after):
    """what has changed in a screen, as lines: its own attributes, its widgets, and what is below them"""
    lines = [f"  ~ the screen: {k} {before.get(k, '-')} -> {after.get(k, '-')}" for k in sorted((set(before.attrib) | set(after.attrib)) - {ymlrender.MARK}) if before.get(k) != after.get(k)]
    lines += ymlrender.diffTree(before, after)
    if not lines:
        old, new = [content(e) for e in before], [content(e) for e in after]
        if sorted(old) == sorted(new):
            return ["  ~ the order of the widgets"]
        lines = [f"  ~ inside of {e.get('name') or e.get('source') or e.get('addon') or e.tag}{mark(e)}" for e, c in zip(after, new) if c not in old]
        lines += [f"  - {e.tag} {e.get('name') or e.get('source') or e.get('addon') or ''}" for e, c in zip(before, old) if c not in new and not lines]
    return lines


# ----------------------------------------------------------------------------------------------- the checks of the compiled skin

def twice(screens):
    out = {}
    for name, screen in screens.items():
        seen = {}
        for w in screen.iter("widget"):
            widget = w.get("name")
            if not widget:
                continue
            for other in seen.get(widget, ()):
                if w.get("objectTypes") == other.get("objectTypes") and w.get("objectTypesInverted") == other.get("objectTypesInverted") and w.get("conditional") == other.get("conditional"):
                    out[f"{name}: {widget} is there twice"] = mark(w)
            seen.setdefault(widget, []).append(w)
    return out


class Places:
    """finds files with the case of their names, a directory is listed once"""

    def __init__(self, dirs, fontdirs):
        self.dirs, self.listed = dirs, {}
        self.fontdirs = [d for d in fontdirs if os.path.isdir(d)]

    def has(self, path):
        d, name = os.path.split(os.path.normpath(path))
        if d not in self.listed:
            try:
                self.listed[d] = set(os.listdir(d))
            except OSError:
                self.listed[d] = set()
        return name in self.listed[d]

    def find(self, name):
        name = name.replace("~/", "")
        if name.startswith("../images/") and self.find(name[3:]):    # the build copies these from Common to the plugin (gitupdatepics)
            return True
        if name.endswith((".ttf", ".otf", ".ttc")) and "/" not in name:    # one of the box
            return not self.fontdirs or any(self.has(os.path.join(d, name)) for d in self.fontdirs + self.dirs)
        return any(self.has(os.path.join(d, name)) for d in self.dirs)


def pictures(screens, rest, places):
    """the files that are named in the compiled skin but are not there: line -> mark"""
    used = {}
    for owner, top in list(screens.items()) + [(None, e) for e in rest]:
        for e in top.iter():
            for text in [v for k, v in e.attrib.items() if k != ymlrender.MARK] + [e.text or ""]:
                if "." in text:
                    for found in PICTURE.findall(text):
                        used.setdefault(found.strip(), []).append((owner, e))
            if e.tag == "font" and e.get("filename"):
                used.setdefault(e.get("filename"), []).append((owner, e))
    out = {}
    for name, where in sorted(used.items()):
        if name.startswith(("/", "_", ".")) and not name.startswith("..") or "%" in name:    # of the box, an ending only, or put together
            continue
        owners = list(dict.fromkeys(o for o, _e in where if o))
        what = f" ({', '.join(owners[:3])}{f' and {len(owners) - 3} more' if len(owners) > 3 else ''})" if owners else ""
        if not places.find(name):
            out[f"{name} is missing{what}"] = mark(where[0][1])
        elif " " in name:
            out[f"'{name}' has a blank in its name{what}"] = mark(where[0][1])
    return out


# ------------------------------------------------------------------------------------------------------- the checks of the sources

def readSources(directory):
    """name without ending -> text, of the .yml of a directory; several at a time, a share is slow"""
    if not os.path.isdir(directory):
        return {}
    names = [f for f in os.listdir(directory) if f.endswith(".yml")]

    def read(f):
        with open(os.path.join(directory, f), encoding="utf-8") as file:
            return file.read()
    with concurrent.futures.ThreadPoolExecutor(16) as pool:
        return {f[:-4]: text for f, text in zip(names, pool.map(read, names))}


def sourcesCheck(check, own, common, before):
    """the structure of the sources; before has the problems of the revision (None: these are the ones of the revision)"""
    def problem(line):
        check.problem(line, before is not None and line in before)
    code = {n: COMMENT.sub("", t) for n, t in {**common, **own}.items()}
    reached, todo = set(), ["skin"]
    while todo:
        name = todo.pop()
        if name not in reached and name in code:
            reached.add(name)
            todo += NAME.findall(code[name])
    for name in sorted(set(own) - reached):
        problem(f"{name}.yml: nothing includes it")
    for name in sorted(own):
        text = code[name]
        if name != "skin":
            for inner in re.findall(r'file: "(screen_[^"]+)"', text):
                if not inner.startswith("screen_$"):
                    problem(f"{name}.yml includes the screen {inner}")
        if name in common and name != "skin" and own[name].split() == common[name].split():
            problem(f"{name}.yml is the same as the one of Common")
    same = collections.defaultdict(list)
    for name in own:
        if name.startswith("screenpart_"):
            same[" ".join(code[name].split())].append(name)
    for names in same.values():
        if len(names) > 1:
            check.notes.append("identical: " + ", ".join(sorted(names)))
    everything = "\n".join(code[n] for n in reached)
    for name in sorted(own):
        for parameter in re.findall(r'- param: \{name: "(\w+)"', code[name]):
            if parameter not in {"size", "width", "height"} and not re.search(rf"\$\(?{parameter}\b", code[name]):
                check.notes.append(f"{name}.yml: nothing uses its parameter {parameter}")
        for variable in re.findall(r'- global:(?:\s*\{|\s*\n\s*)name: "(\w+)"', code[name]):
            if not re.search(rf"\$\(?{variable}\b", everything):
                check.notes.append(f"{name}.yml: nothing uses the global {variable}")


def oldNames(root, sub, own, common, oldown):
    """[(file, line, name)] where the docs, the tools and the comments name a screen or a part that is not there. What begins with a small letter can be
    something else (screen_width): it must have been there in the revision"""
    names = set(own) | set(common)
    files = [(os.path.join(root, sub, n + ".yml"), text) for n, text in own.items()]
    for directory in ("docs", "tools", ""):
        where = os.path.join(root, directory)
        for f in sorted(os.listdir(where)) if os.path.isdir(where) else ():
            if f.endswith((".md", ".py", ".allow")) and os.path.isfile(os.path.join(where, f)):
                with open(os.path.join(where, f), encoding="utf-8", errors="replace") as file:
                    files.append((os.path.join(where, f), file.read()))
    out = []
    for path, text in files:
        for n, line in enumerate(text.splitlines(), 1):
            if path.endswith(".yml"):    # only the comments: what the code names is checked by the compiler
                line = "#" + line.partition("#")[2]
            for name in re.findall(r"\bscreen(?:part)?_[A-Za-z]\w*\w(?![\w*<{$-])", line):
                word = name.partition("_")[2]
                if name not in names and (word[0].isupper() or name in oldown) and not re.match(r"X[A-Z]|X+$|Name$|Foo", word) and not any(o.startswith(name) for o in names):
                    out.append((os.path.relpath(path, root).replace(os.sep, "/"), n, name))
    return out


# ------------------------------------------------------------------------------------------------------------ the layout and the tools

def lintPart(xmlfile, names, commondir, resdirs, maindir, work):
    """the findings of some screens; runs in a process of its own"""
    skin, _xml = ymlrender.build(xmlfile, [], commondir, resdirs, work, maindir)
    renderer = ymlrender.Renderer(skin, None, False, "scene", False)
    for name in names:
        ymlrender.lintScreen(renderer, name, 0, 3.0)
    return [f for f in skin.findings if f[0] != "info"]


def lint(pool, xmlfile, names, commondir, resdirs, maindir, work, parts):
    jobs = [pool.submit(lintPart, xmlfile, names[i::parts], commondir, resdirs, maindir, work) for i in range(min(parts, len(names)))]
    return list(dict.fromkeys(f for job in jobs for f in job.result()))


def runTool(path, *args):
    done = subprocess.run([sys.executable, path] + list(args), capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
                          env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1"))
    return done.returncode, [line for line in (done.stdout + done.stderr).splitlines() if line.strip()]


# ------------------------------------------------------------------------------------------------------------------------- a skin

class SkinCheck:
    def __init__(self, args, domain, sub):
        self.args, self.domain, self.sub = args, domain, sub
        self.root = os.path.join(args.copy, domain)
        self.skindir = os.path.join(self.root, sub)
        self.commondir = commonDir(os.path.join(args.copy, "Common"), sub)
        self.maindir = os.path.join(args.copy, "CinemaSkinCockpit", "src", "skin", os.path.basename(sub))
        self.work = ymlrender.workDir(os.path.join(self.skindir, "skin.yml"))
        self.resdirs = [self.skindir, self.commondir, os.path.dirname(self.commondir)]
        self.checks, self.compare = [], ""
        self.changed, self.after, self.before = [], {}, {}

    def check(self, name):
        self.checks.append(Check(name))
        return self.checks[-1]

    def run(self):
        skinyml = os.path.join(self.skindir, "skin.yml")
        with concurrent.futures.ThreadPoolExecutor(2) as threads:
            # the cache of ymlrender is used for the current state; that of the revision lies beside it
            now = threads.submit(compiled, skinyml, self.commondir, self.work, self.domain)
            old = threads.submit(self.compileRevision)
            xmlfile, messages = now.result()
            oldfile, oldmessages = old.result()
        try:
            check = self.check("compile")
            for m in messages:
                line = re.sub(r"\S*[\\/](?=[\w-]+\.(?:yml|xml))", "", m)
                check.problem(line, line in {re.sub(r"\S*[\\/](?=[\w-]+\.(?:yml|xml))", "", o) for o in oldmessages})
            if xmlfile is None:
                return
            self.after, rest = parsed(xmlfile)
            check.info = f"{len(self.after)} screens"
            oldrest = None
            if oldfile:
                self.before, oldrest = parsed(oldfile)
                self.comparison(rest, oldrest)
            self.compiledChecks(rest, oldrest)
            with concurrent.futures.ThreadPoolExecutor(6) as threads:
                jobs = [threads.submit(self.tool, name, xmlfile, oldfile) for name in TOOLS + ("skinfit.py",)]
                users = None if self.args.no_users else threads.submit(self.users)
                sources = threads.submit(self.sources)
                layout = None if self.args.no_render else threads.submit(self.layout, xmlfile, oldfile)
                for name, job in [("sources", sources), ("lint", layout), ("users", users)] + list(zip(TOOLS + ("skinfit.py",), jobs)):
                    if job and job.exception():    # a check that breaks is a problem, the others still count
                        self.check(name).problem(f"the check has failed: {job.exception().__class__.__name__}: {job.exception()}")
                    elif job:
                        self.checks += job.result()
        finally:
            if xmlfile and os.path.isfile(xmlfile):
                os.remove(xmlfile)

    def compileRevision(self):
        for then in (False, True):
            found = revisionTree(self.args.dev, self.domain, self.sub, self.args.rev, self.work, then)
            if isinstance(found, str):
                self.compare = f"not compared: {found}"
                return None, []
            skinyml, commondir, self.sha, compiler = found
            self.oldtree = (os.path.dirname(skinyml), commondir)
            xmlfile, messages = compiledOnce(skinyml, commondir, os.path.join(os.path.dirname(os.path.dirname(skinyml)), "work"), self.domain, compiler)
            if xmlfile:
                self.sha += ", with the compiler of that time" if then else ""
                return xmlfile, messages
        last = messages[0].strip().splitlines()[-1].strip()
        self.compare = f"not compared, {self.args.rev} ({self.sha}) does not compile: {last}"
        return None, []

    def comparison(self, rest, oldrest):
        new = sorted(set(self.after) - set(self.before))
        gone = sorted(set(self.before) - set(self.after))
        self.changed = sorted(n for n in self.after if n in self.before and content(self.after[n]) != content(self.before[n]))
        self.compare = f"against {self.args.rev} ({self.sha}): {len(self.changed)} screens changed, {len(new)} new, {len(gone)} gone"
        if [content(e) for e in rest] != [content(e) for e in oldrest]:
            self.compare += ", the part outside the screens changed"
        self.lists = [("changed", self.changed), ("new", new), ("gone", gone)]

    def compiledChecks(self, rest, oldrest):
        check = self.check("twice")
        before = twice(self.before)
        for line, where in twice(self.after).items():
            check.problem(line + where, line in before)
        check = self.check("pictures")
        # the pictures a plugin has for all skins, and, for the skin of a plugin, those of the main skins
        dirs = self.resdirs + [os.path.join(self.root, "src", "skin"), os.path.join(self.root, "src")] + ([] if self.domain.endswith("SkinCockpit") else [self.maindir])
        places = Places(dirs, [os.path.join(self.args.dev, "enigma2", "data", "fonts"), os.path.join(self.args.dev, "..", "..", "usr", "share", "fonts")])
        before = pictures(self.before, oldrest, places) if oldrest is not None else {}
        old = {line.split(" (")[0] for line in before}
        for line, where in pictures(self.after, rest, places).items():
            if line.startswith("~/") and not line.startswith("~/..") and self.domain.endswith("SkinCockpit"):    # ~ is the directory of the plugin whose screen it is (skin_path)
                check.notes.append(f"{line.replace(' is missing', ' is a picture of the plugin of the screen, not of the skin')}{where}")
            else:
                check.problem(line + where, line.split(" (")[0] in old)

    def sources(self):
        own, common = readSources(self.skindir), {**readSources(os.path.dirname(self.commondir)), **readSources(self.commondir)}
        check, names = Check("sources"), Check("old names")
        before, oldown = None, None
        if self.before:
            oldown, oldcommon = readSources(self.oldtree[0]), {**readSources(os.path.dirname(self.oldtree[1])), **readSources(self.oldtree[1])}
            first = Check("")
            sourcesCheck(first, oldown, oldcommon, None)
            before = set(first.problems)
        sourcesCheck(check, own, common, before)
        oldlines = set()
        if self.before:
            oldlines = {(path, name) for path, _n, name in oldNames(os.path.join(self.oldtree[0], *[".."] * len(self.sub.split("/"))), self.sub, oldown, oldcommon, oldown)}
        for path, n, name in oldNames(self.root, self.sub, own, common, oldown or {}):
            if "plan" in os.path.basename(path):    # it says what was, or was meant to be
                names.notes.append(f"{path}:{n} names {name}")
            else:
                names.problem(f"{path}:{n} names {name}", (path, name) in oldlines)
        return [check, names]

    def layout(self, xmlfile, oldfile):
        check = Check("lint")
        parts = max(2, min(8, (os.cpu_count() or 4) - 1))
        with concurrent.futures.ProcessPoolExecutor(parts) as pool:
            found = lint(pool, xmlfile, sorted(self.after), self.commondir, self.resdirs, self.maindir, self.work, parts)
            old = None
            suspects = sorted({f[1] for f in found if f[1] in self.before})
            if oldfile and suspects:
                old = {(f[1], re.sub(r"\[.*?\]|\(the other is at .*?\)", "", f[2])) for f in lint(pool, oldfile, suspects, self.oldtree[1], self.resdirs, self.maindir, self.work, parts)}
        groups = {}
        for level, screen, message, where in found:
            groups.setdefault((message, where), []).append((level, screen))
        for (message, where), items in groups.items():
            names = [s for _l, s in items if s]
            line = f"{names[0] if names else '(skin)'}{f' and {len(names) - 1} more' if len(names) > 1 else ''}: {message}" + (f"   [{where}]" if where else "")
            plain = re.sub(r"\[.*?\]|\(the other is at .*?\)", "", message)
            check.problem(line, bool(old) and all((s, plain) in old for _l, s in items))
        return [check]

    def users(self):
        check = Check("users")
        code = ymlusers.Code(self.args.copy, box=ymlusers.boxPlugins(self.args.dev))
        users = ymlusers.Users(code, self.domain)
        names = set() if self.domain.endswith("SkinCockpit") else ymlusers.mainScreens(code.dev, self.domain)
        used = ymlusers.screenUsers(users, self.after, names)
        oldused = ymlusers.screenUsers(users, self.before, names)
        old = {(s, w) for s, w, _m, _c in ymlusers.unknownWidgets(users, self.before, oldused)}
        for screen, widget, where, classes in ymlusers.unknownWidgets(users, self.after, used):
            check.problem(f"{screen}: {', '.join(classes[:2])} has no widget {widget}" + (f"   [{where}]" if where else ""), (screen, widget) in old)
        old = {(s, c) for s, _w, c in ymlusers.lackingWidgets(users, self.before, oldused)}
        for screen, widgets, cls in ymlusers.lackingWidgets(users, self.after, used):
            check.problem(f"{screen}: {cls} rejects it, it insists on {', '.join(widgets)}", (screen, cls) in old)
        old = {n for n, _p, _a in ymlusers.classesWithoutScreen(users, set(self.before) | names)} if self.before else set()
        for name, place, asked in ymlusers.classesWithoutScreen(users, set(self.after) | names):
            check.problem(f"the class {name} ({place}) has no screen, it asks for {asked}", name in old)
        idle = collections.defaultdict(list)
        for name, info in sorted(used.items()):
            if info["status"] in {"none", "behind", "named", "compiled"}:
                if self.before and name not in self.before and info["status"] != "compiled":
                    check.problem(f"{name} is new, but {ymlusers.STATUS[info['status']]}" + (f": {info['note']}" if info["note"] else ""))
                elif info["status"] == "behind":
                    check.notes.append(f"{name} is only a fallback, {info['note']}")
                else:
                    idle[info["status"]].append(name)
        if idle["none"] or idle["named"]:
            check.notes.append(f"{len(idle['none']) + len(idle['named'])} screens no code asks for (ymlusers {self.domain} lists them)")
        if idle["compiled"]:
            check.notes.append(f"{len(idle['compiled'])} screens are only named in compiled code")
        return [check]

    def tool(self, name, xmlfile, oldfile):
        path = os.path.join(self.root, "tools", name)
        if name == "skinfit.py":
            if not os.path.isfile(path):    # it knows no skin in particular
                path = os.path.join(self.args.copy, "CinemaSkinCockpit", "tools", name)
            args = [xmlfile]
        else:
            args = [self.args.copy] if name == "menuiconcheck.py" else []
        if not os.path.isfile(path) or os.path.basename(self.sub) != "default":
            return []
        check = Check(name[:-3])
        code, lines = runTool(path, *args)
        if code:
            before = set()
            old = os.path.join(self.oldtree[0], "..", "..", "..", "tools", name) if self.before else ""
            if old and os.path.isfile(old):    # the tool of the revision, run on its sources
                before = {re.sub(r":\d+", "", line) for line in runTool(os.path.normpath(old), *([oldfile] if name == "skinfit.py" else args))[1]}
            for line in lines[:-1] or lines:
                check.problem(line, re.sub(r":\d+", "", line) in before)
        if lines:
            check.info = lines[-1].strip()[:110]
        return [check]

    # the result

    def report(self, out):
        verbose = self.args.verbose
        out.append(f"{self.domain}" + ("" if os.path.basename(self.sub) == "default" else f" ({os.path.basename(self.sub)})") + (f": {self.compare}" if self.compare else ""))
        for what, names in getattr(self, "lists", ()):
            if names and (verbose or len(names) <= 20 or what != "changed"):
                out.append(f"    {what}: {', '.join(names)}")
        if self.args.changes:
            for name in self.changed:
                lines = describeChanges(self.before[name], self.after[name])
                out.append(f"  {name}: {len(lines)} change{'s' if len(lines) != 1 else ''}")
                out += ["  " + line for line in lines]
        for check in self.checks:
            fresh = [p for p in check.problems if p not in check.old]
            old = [p for p in check.problems if p in check.old]
            if check.problems:
                text = f"{len(check.problems)} problem{'s' if len(check.problems) != 1 else ''}" + (f", {len(old)} of them from before" if old and fresh else ", from before" if old else "")
            else:
                text = check.info
            if check.notes and not verbose:
                text += (", " if text else "") + f"{len(check.notes)} note{'s' if len(check.notes) != 1 else ''}"
            out.append(f"  {'FAIL' if check.problems else 'ok':<5} {check.name:<20} {text}".rstrip())
            lines = fresh + [f"(before) {p}" for p in old]
            for line in lines if verbose else lines[:SHOWN]:
                out.append(f"          {line}")
            if len(lines) > SHOWN and not verbose:
                out.append(f"          and {len(lines) - SHOWN} more (-v)")
            if verbose:
                out += [f"          note: {n}" for n in check.notes]
        return sum(len(c.problems) for c in self.checks), sum(len(c.old) for c in self.checks)


def skinsOf(dev, domain):
    """the skin directories of a plugin that have a Mosaic source"""
    base = os.path.join(dev, domain, "src", "skin")
    return [f"src/skin/{d}" for d in sorted(os.listdir(base)) if os.path.isfile(os.path.join(base, d, "skin.yml"))] if os.path.isdir(base) else []


def parseArgs(argv):
    p = argparse.ArgumentParser(prog="ymlcheck", description="All checks of a Mosaic skin in one command.")
    p.add_argument("domains", nargs="+", metavar="domain", help="the plugin whose skin is checked; all: every plugin with a Mosaic skin")
    p.add_argument("--rev", default="HEAD", help="the git revision the screens are compared with (default HEAD)")
    p.add_argument("--changes", action="store_true", help="print what has changed in the widgets of every screen")
    p.add_argument("--no-render", action="store_true", help="without the lint of the layout (it takes the most time)")
    p.add_argument("--no-users", action="store_true", help="without the comparison with the code")
    p.add_argument("-v", dest="verbose", action="store_true", help="print the notes and all lines")
    p.add_argument("--dev", default=DEV, help="the directory of the plugins (default: where SkinMosaic is)")
    args = p.parse_args(argv)
    args.dev = ymlusers.posix(args.dev)
    if "all" in args.domains:
        args.domains = [d for d in sorted(os.listdir(args.dev)) if skinsOf(args.dev, d) and d != "Common"]
    return args


def main(argv):
    args = parseArgs(argv)
    wanted = set(args.domains) | {"Common", "CinemaSkinCockpit"}
    if not args.no_users:
        wanted |= {d for d in os.listdir(args.dev) if d not in {"SkinMosaic", "oatv-enigma2"} and os.path.isdir(os.path.join(args.dev, d, "src"))} | {"enigma2"}
    args.copy = mirror(args.dev, sorted(d for d in wanted if os.path.isdir(os.path.join(args.dev, d))), set(args.domains) | {"Common", "CinemaSkinCockpit"})
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    problems = old = 0
    failed, done = [], 0
    for domain in args.domains:
        skins = skinsOf(args.dev, domain)
        if not skins:
            print(f"{domain}: no Mosaic skin (src/skin/*/skin.yml)")
            failed.append(domain)
        for sub in skins:
            skin = SkinCheck(args, domain, sub)
            skin.run()
            lines = []
            found, before = skin.report(lines)
            print("\n".join(lines), flush=True)
            problems, old, done = problems + found, old + before, done + 1
            if found:
                failed.append(domain)
    what = f"{done} skin{'s' if done != 1 else ''}"
    if problems:
        print(f"ymlcheck: {what}: {problems} problem{'s' if problems != 1 else ''} ({problems - old} new, {old} from before) in {', '.join(dict.fromkeys(failed))}")
        return 1
    if failed:
        print(f"ymlcheck: nothing to check in {', '.join(failed)}")
        return 2
    print(f"ymlcheck: {what}: no problems")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
