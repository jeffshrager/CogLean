#!/usr/bin/env python3
"""Exact-fraction prototype of the Cockpit package, with the same semantics as the
Lean definitions (CogLib's Memory/Activation and Cockpit/*.lean). It checks each
formula on a grid before, and independently of, its proof, and prints the values the
Lean witnesses use.

Run: python3 Cockpit/analysis/cockpit_check.py
"""
from fractions import Fraction as F
from itertools import product

# --- CogLib Memory/Activation: state = (now, [(code, uses)]) ---

def base(now, uses):
    return sum((F(1, now - t) if now > t else F(0) for t in uses), F(0))  # 1/0 = 0, as in Lean

def mism(fs, x, y):
    g = lambda c, f: c[f] if f < len(c) else 0
    return sum(g(x, f) != g(y, f) for f in fs)

def study(s, x):
    now, cs = s
    if any(c == x for c, _ in cs):
        return now + 1, [(c, [now] + u) if c == x else (c, u) for c, u in cs]
    return now + 1, cs + [(x, [now])]

def study_all(s, xs):
    for x in xs:
        s = study(s, x)
    return s

def wait(s, d): return s[0] + d, s[1]

def retrieve(P, s, x):
    """{outcome: probability}; None is failure. Codes are distinct in studied states."""
    fs, mu, theta = P
    w = {None: theta}
    for c, u in s[1]:
        w[c] = base(s[0], u) * mu ** mism(fs, x, c)
    T = sum(w.values())
    return {o: v / T for o, v in w.items()}

def rehearse(s, y, j):
    return s[0], [(c, [s[0] - 1] * j + u) if c == y else (c, u) for c, u in s[1]]

EMPTY = (0, [])
H = lambda n: sum((F(1, k) for k in range(1, n + 1)), F(0))
bits = lambda n, k: tuple(n >> i & 1 for i in range(k))
checked = 0
def check(b, msg):
    global checked
    checked += 1
    assert b, msg

# --- 1. Delay ---
P0 = ((0,), F(1, 2), F(1, 10))
hist = [bits(i, 3) for i in (1, 3, 1, 5)]
s = study_all(EMPTY, hist)
y = bits(1, 3)
uses = sum(len(u) for c, u in s[1] if c == y)
print("1. Recall of one code after a delay (theta = 1/10), and the bound uses/(theta d):")
for d in (1, 10, 100, 1000):
    p = retrieve(P0, wait(s, d), y).get(y)
    print(f"   d={d:5d}  p={float(p):.4f}  bound={float(uses / (P0[2] * d)):.4f}")
for d in range(1, 300):
    p = retrieve(P0, wait(s, d), y).get(y)
    check(p <= uses / (P0[2] * d), "recall bound")
    for k in (2, 3):
        check(1 - (1 - p) ** k <= k * uses / (P0[2] * d), "crew bound")

# Rehearsal: raises the code seen, lowers the others, right or wrong alike
for j in (1, 2, 5):
    a, b = retrieve(P0, s, y), retrieve(P0, rehearse(s, y, j), y)
    check(b[y] > a[y] and all(b[o] < a[o] for o in a if o != y), "rehearsal")

# --- 2. Experience ---
print("2. After n flights (theta = 1/2): today's number, a bug's meaning")
th = F(1, 2)
Pn = ((0,), F(1, 2), th)                  # the cue is feature 0, shared by every flight
for n in range(1, 25):
    flights = [(0,) + bits(i, 5) for i in range(n)]
    p = retrieve(Pn, study_all(EMPTY, flights), (0,))[flights[-1]]
    q = retrieve(Pn, study_all(EMPTY, [(0, 1)] * n), (0,))[(0, 1)]
    check(p == 1 / (th + H(n)), "number recall formula")
    check(q == H(n) / (th + H(n)), "meaning recall formula")
    if n in (1, 2, 5, 10, 24):
        print(f"   n={n:3d}  number={float(p):.3f}  meaning={float(q):.3f}")
# Boundary: a cue that fully separates flights (mu = 0 on a mismatch) removes the effect
Ps = (tuple(range(6)), F(0), th)
for n in (1, 10, 24):
    flights = [(0,) + bits(i, 5) for i in range(n)]
    check(retrieve(Ps, study_all(EMPTY, flights), flights[-1])[flights[-1]] == 1 / (th + 1), "separated")

# Routes: the region of the dial, by numbers or by position, for any increasing scale
CARD = [227, 177, 152, 128]
region = lambda marks, v: sum(v < m for m in marks)
for v in range(100, 260):
    for pos in (lambda v: 3 * v + 7, lambda v: v * v):
        check(region(CARD, v) == region([pos(m) for m in CARD], pos(v)), "routes")
    check((abs(v - 128) <= 5) == (3 * 123 <= 3 * v <= 3 * 133), "salmon bug")

# --- 3. Cross-checks ---
print("3. Both bugs set from a card that is wrong with probability alpha; slip eps each")
def copy(c, eps, vals):                   # a slip lands uniformly on another value
    o = [v for v in vals if v != c]
    return {c: 1 - eps, **{v: eps / len(o) for v in o}}
V = range(4)
for al, e in product((F(0), F(1, 100), F(1, 10)), (F(0), F(1, 100), F(1, 10))):
    undet = single = spoken = up = F(0)
    for c, pc in copy(0, al, V).items():  # 0 is the right card
        for a, pa in copy(c, e, V).items():
            if a != 0: single += pc * pa
            # spoken route: the PF copies what the PNF read, a
            for b, pb in copy(a, e, V).items():
                if a == b and a != 0: spoken += pc * pa * pb
            for b, pb in copy(c, e, V).items():
                if a == b and a != 0:     # wrong, and the bug-to-bug check passes
                    undet += pc * pa * pb
                    if c == 0: up += pc * pa * pb  # and the weight check passes
    check(undet >= al * (1 - e) ** 2, "floor")
    check(up <= e ** 2, "square bound")
    check(spoken >= (1 - al) * e * (1 - e), "spoken route")
    print(f"   alpha={float(al):.2f} eps={float(e):.2f}  one pilot={float(single):.4f}"
          f"  two, posted card={float(undet):.5f}  two, spoken={float(spoken):.5f}  +weight check={float(up):.6f}")

# Slips from memory: hold all four bug speeds then set them, or read one, set one
print("   Setting four bugs from memory (cue: which bug; the code: bug, speed):")
def item(i, speed): return bits(i, 2) + bits(speed, 8)
ITEMS = [item(i, v) for i, v in enumerate(CARD)]
Pb = ((0, 1), F(1, 4), F(1, 10))
def batch(P):
    s = study_all(EMPTY, ITEMS); out = []
    for i in range(4):
        out.append(retrieve(P, wait(s, i), bits(i, 2))); 
    return out
def interleaved(P):
    s, out = EMPTY, []
    for i in range(4):
        s = study(s, ITEMS[i]); out.append(retrieve(P, s, bits(i, 2))); s = wait(s, 1)
    return out
def scores(rs):
    ok = wrong = None; ok = F(1); wrong = F(1)
    for i, r in enumerate(rs):
        ok *= r[ITEMS[i]]; wrong *= r[ITEMS[i]] + r[None]
    return ok, 1 - wrong
for name, f in (("hold all", batch), ("one at a time", interleaved)):
    ok, wr = scores(f(Pb))
    print(f"     {name:14s} all right={ok} = {float(ok):.3f}   some bug set wrong={float(wr):.3f}")
grid = [((0, 1), F(m, 10), F(t, 10)) for m in range(0, 11) for t in range(1, 31)]
bad = [g for g in grid if scores(interleaved(g))[0] <= scores(batch(g))[0]]
badw = [g for g in grid if scores(interleaved(g))[1] > scores(batch(g))[1]]
print(f"     settings where one-at-a-time is not better: all right {len(bad)}/{len(grid)}, wrong settings {len(badw)}/{len(grid)}")
if bad[:3] or badw[:3]: print("      e.g.", bad[:3], badw[:3])

print(f"All {checked} checks passed.")
