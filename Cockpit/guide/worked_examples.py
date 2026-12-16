#!/usr/bin/env python3
"""The worked-example numbers in the guide, exactly, from the prototype's definitions.

Run from anywhere: python3 Cockpit/guide/worked_examples.py
"""
import contextlib, io, math, os
src = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "analysis", "cockpit_check.py")
with contextlib.redirect_stdout(io.StringIO()):
    exec(open(src).read())
f = lambda q: f"{q} = {float(q):.4f}"
print("Two pilots, theta=1/10: recall of v after delay d (pilot 1, pilot 2, either)")
P, v = ((0,), F(1, 2), F(1, 10)), (1, 0, 0)
s1, s2 = study_all(EMPTY, [(1, 1, 0), v]), study_all(EMPTY, [v])
either = []
for d in range(0, 31):
    a, b = retrieve(P, wait(s1, d), v)[v], retrieve(P, wait(s2, d), v)[v]
    either.append(1 - (1 - a) * (1 - b))
    if d in (0, 1, 2, 5, 10, 20, 23): print(f"  d={d:2d}  {f(a)}  {f(b)}  {f(either[-1])}")
print("  first delay with either < 9/10:", next(d for d, p in enumerate(either) if p < F(9, 10)))
print("Telling:", {k: str(x) for k, x in retrieve(P, study_all(EMPTY, [(1, 1), (1, 0)]), (1,)).items()},
      {k: str(x) for k, x in retrieve(P, rehearse(study_all(EMPTY, [(1, 1), (1, 0)]), (1, 1), 2), (1,)).items()})
print("Experience, theta=1/2")
for n in (1, 2, 3, 10): print(f"  n={n:2d}  H={H(n)}  number {f(1/(F(1,2)+H(n)))}  meaning {f(H(n)/(F(1,2)+H(n)))}")
for p in (.2, .1): print(f"  number recall falls to {p} near flight {math.exp(1/p - .5 - .5772):.0f}")
print("Setting bugs, chance each is right")
for nm, g in (("hold all", batch), ("one at a time", interleaved)):
    print(" ", nm, [f(r[ITEMS[i]]) for i, r in enumerate(g(Pb))], "all:", f(scores(g(Pb))[0]))
al, e = F(1, 100), F(1, 10)
print("Cross-check:", f((1 - al) * e**2 / 3), "+", f(al * ((1 - e)**2 + 2 * (e / 3)**2)), "=",
      f((1 - al) * e**2 / 3 + al * ((1 - e)**2 + 2 * (e / 3)**2)))
