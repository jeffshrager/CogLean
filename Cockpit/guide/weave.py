#!/usr/bin/env python3
"""A small literate-programming tool for Lean.

python3 weave.py NAME  reads NAME.lit and writes NAME.tex (woven) and NAME.lean (tangled).
In a .lit file:
  <<Name>>=   starts a named piece of Lean, and a line holding only @ ends it
  <<!Name>>=  the same, but the piece isn't shown
  <<Name>>    inside a piece, stands for that piece
  ~ text      inside a piece, is gray context: shown, but not part of the program
  <<*Name>>   in the prose, shows that piece fully assembled (<<*>>: the whole program)
  |name|      in the prose, is set as code
Each piece is shown where it belongs: the pieces that enclose it are in gray around it, and
whatever is left out is "...". The first piece is the root of the program.
"""
import re, sys
name = sys.argv[1]
chunks, parts, prose, cur = {}, [], [], None
def flush():
    parts.append(("prose", "\n".join(prose))); prose.clear()
for l in open(name + ".lit").read().split("\n"):
    if cur is None and (m := re.match(r"<<([^*].*)>>=$", l)):
        flush(); cur = m[1].lstrip("!"); body = []; hidden = m[1][0] == "!"
    elif cur is None and (m := re.match(r"<<\*(.*)>>$", l)):
        flush(); parts.append(("whole", m[1]))
    elif cur is not None and l == "@":
        assert cur not in chunks, cur
        chunks[cur] = body; cur = None
        if not hidden: parts.append(("piece", list(chunks)[-1]))
    else: (prose if cur is None else body).append(l)
flush()
REF = re.compile(r"(\s*(?:· )?)<<(.+)>>$")
root = next(iter(chunks))
parent = {m[2]: c for c, b in chunks.items() for l in b if (m := REF.match(l))}
assert set(parent) == set(chunks) - {root}, "undefined or unused pieces"
spaces = lambda s: " " * len(s)

def hang(lead, lines):
    """Put lines after a lead such as '  · ', the rest aligned under the first."""
    for i, t in enumerate(lines): yield (lead if i == 0 else spaces(lead)) + t if t else t
def tangle(c):
    for l in chunks[c]:
        if l.startswith("~"): continue
        if m := REF.match(l): yield from hang(m[1], list(tangle(m[2])))
        else: yield l
with open(name + ".lean", "w") as o:
    o.write(f"-- Tangled from {name}.lit by weave.py. Edit that, not this.\n" + "\n".join(tangle(root)) + "\n")

KW = r"\b(theorem|def|by|have|intro|by_cases|rcases|with|fun|import|namespace|end|omega|simp|only|rw|congr|funext|exact|decide)\b"
bold = lambda l: re.sub(KW, r"\\textbf{\1}", l)
dim = lambda l: rf"\dim{{{bold(l)}}}" if l.strip() else l
note = lambda m: m[1] + rf"...  \dim{{-- {m[2][0].lower() + m[2][1:]}}}"
def focus(c):
    return [note(m) if (m := REF.match(l)) else bold(l) for l in chunks[c] if not l.startswith("~")]
def in_place(c):
    """The piece, in black, inside the pieces that enclose it, in gray."""
    lines = focus(c)
    while c != root:
        up = parent[c]
        i = next(i for i, l in enumerate(chunks[up]) if (m := REF.match(l)) and m[2] == c)
        lead = REF.match(chunks[up][i])[1]
        if up == root:
            lines = [dim(l[2:]) for l in chunks[c] if l.startswith("~")] + list(hang(lead, lines))
        else:
            side = lambda ls: [dim(m[1] + "...") if (m := REF.match(l)) else dim(l) for l in ls if not l.startswith("~")]
            lines = side(chunks[up][:i]) + list(hang(lead, lines)) + side(chunks[up][i+1:])
        c = up
    return lines
verb = lambda lines: "\\begin{Verbatim}[commandchars=\\\\\\{\\}]\n" + "\n".join(lines) + "\n\\end{Verbatim}\n"
keep = lambda t: "\\par\\medskip\\noindent\\begin{minipage}{\\linewidth}\n" + t + "\\end{minipage}\\par\\medskip\n"
code = lambda m: r"\code{" + m[1].replace("_", r"\_\allowbreak{}") + "}"
show = {"prose": lambda t: re.sub(r"\|([^|\n]+)\|", code, t),
        "piece": lambda c: keep(verb(in_place(c))),
        "whole": lambda c: verb(map(bold, tangle(c or root)))}  # may run over a page
head = r"""\documentclass[11pt]{article}
\usepackage[utf8]{inputenc}\usepackage[T1]{fontenc}\usepackage{lmodern}
\usepackage[margin=1in]{geometry}\usepackage{amsmath,amssymb,xcolor,fvextra}
\DeclareUnicodeCharacter{2192}{\ensuremath{\to}}
\DeclareUnicodeCharacter{2200}{\ensuremath{\forall}}
\DeclareUnicodeCharacter{00B7}{\ensuremath{\cdot}}
\fvset{fontsize=\small,frame=leftline,framesep=3mm,framerule=0.6pt,rulecolor=\color{gray!50}}
\DeclareUnicodeCharacter{2194}{\ensuremath{\leftrightarrow}}
\DeclareUnicodeCharacter{2260}{\ensuremath{\neq}}
\DeclareUnicodeCharacter{2203}{\ensuremath{\exists}}
\newcommand{\code}[1]{\texttt{#1}}
\newcommand{\dim}[1]{\textcolor{gray}{#1}}
\setlength{\parskip}{0.5ex}
\begin{document}\sloppy
""".replace(r"\newcommand{\dim}", r"\renewcommand{\dim}")
with open(name + ".tex", "w") as o:
    o.write(head + "\n".join(show[k](b) for k, b in parts) + "\n\\end{document}\n")
