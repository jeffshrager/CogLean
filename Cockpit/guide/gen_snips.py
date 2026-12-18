#!/usr/bin/env python3
"""Extract the Lean that the guide quotes, so that the guide can't drift from the source.

Writes, under snips/:
  <File>.<name>.txt       a declaration's statement (a theorem's, up to its proof)
  <File>.<name>.full.txt  the whole declaration
  lines.tex               where each declaration is (for \\leanref)
  index.tex               every declaration, with the first sentence or two of its docstring
Run by `make`. Fails if the guide cites a declaration that doesn't exist.
"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
PKG = ["Media", "Delay", "Experience", "SpeedTask", "CrossCheck", "Slips", "Coupling"]
FILES = {f: f"Cockpit/Cockpit/{f}.lean" for f in PKG}
FILES |= {"Activation": "CogLib/CogLib/Memory/Activation.lean",
          "Distribution": "CogLib/CogLib/Rep/Distribution.lean",
          "Features": "CogLib/CogLib/Rep/Features.lean",
          "Practice": "CogLib/CogLib/Process/Practice.lean",
          "ActivationReal": "Cockpit/real/cockpit_real/activation_real.lean",
          "ExperienceReal": "Cockpit/real/cockpit_real/experience.lean",
          "Bridges": "Cockpit/real/cockpit_real/bridges.lean"}
DECL = re.compile(r"^(?:noncomputable )?(theorem|def|abbrev|structure)\s+([^\s({\[:]+)")
STOP = re.compile(r"^(/--|/-!|theorem |def |noncomputable |abbrev |structure |omit |end |namespace |variable |open )")
SP = {"_": r"\_", "&": r"\&", "%": r"\%", "#": r"\#", "{": r"\{", "}": r"\}", "^": r"\^{}", "$": r"\$"}
esc = lambda s: "".join(SP.get(c, c) for c in s)

def doc_to_tex(s):
    ss = re.split(r"(?<=[.])(?<!Fig\.)\s+(?=[A-Z…*`(])", re.sub(r"(?<![\w*])\*([^*`]+)\*(?![\w*])", r"\1", s.replace("**", "")))
    s = ss[0] if len(ss[0]) > 40 or len(ss) == 1 else " ".join(ss[:2])
    return "".join(r"\code{" + esc(p) + "}" if i % 2 else esc(p) for i, p in enumerate(s.split("`")))

out = os.path.join(HERE, "snips"); os.makedirs(out, exist_ok=True)
lines_tex, index, known = [], [], set()
for f, path in FILES.items():
    L = open(os.path.join(ROOT, path)).read().split("\n")
    for i, l in enumerate(L):
        m = DECL.match(l)
        if not m: continue
        kind, name = m.groups()
        j = i + 1
        while j < len(L) and not STOP.match(L[j]): j += 1
        full = "\n".join(L[i:j]).rstrip().split("\n")
        stmt = full
        if kind == "theorem":
            for k, t in enumerate(full):
                if re.search(r":=( by)?$", t):
                    stmt = full[:k] + [re.sub(r"\s*:=( by)?$", "", t)]; break
        for suf, body in (("", stmt), (".full", full)):
            open(os.path.join(out, f"{f}.{name}{suf}.txt"), "w").write("\n".join(body) + "\n")
        known.add(f"{f}.{name}")
        lines_tex.append(rf"\expandafter\gdef\csname ln@{f}.{name}\endcsname{{{i+1}}}")
        if f in PKG:
            doc, k = "", i - 1
            if L[k].startswith("omit"): k -= 1
            if L[k].rstrip().endswith("-/"):
                a = k
                while not L[a].startswith("/--"): a -= 1
                doc = re.sub(r"\s+", " ", " ".join(L[a:k+1])).strip()[3:-2].strip()
            index.append((f, kind, name, i + 1, doc))
open(os.path.join(out, "lines.tex"), "w").write("\n".join(lines_tex) + "\n")
with open(os.path.join(out, "index.tex"), "w") as o:
    o.write(r"\begin{longtable}{@{}r>{\raggedright\arraybackslash}p{0.30\linewidth}>{\raggedright\arraybackslash}p{0.60\linewidth}@{}}" + "\n")
    for f in PKG:
        o.write(rf"\multicolumn{{3}}{{l}}{{\rule{{0pt}}{{3ex}}\textbf{{\code{{{f}.lean}}}}}}\\*" + "\n")
        for g, kind, name, ln, doc in index:
            if g == f:
                o.write(rf"{ln} & \code{{{esc(name)}}} & {doc_to_tex(doc) if doc else '---'}\\" + "\n")
with open(os.path.join(out, "index.tex"), "a") as o:
    o.write("\\end{longtable}\n")
tex = open(os.path.join(HERE, "guide.tex")).read()
bad = sorted({f"{a}.{b}" for a, b in re.findall(r"\\(?:leanref|snip|snipfull)\{([A-Z]\w+)\}\{([^}]+)\}", tex)} - known)
if bad: sys.exit("guide cites unknown declarations: " + ", ".join(bad))
print(f"{len(known)} declarations; citations all found")
