#!/usr/bin/env python3
"""What the cue does to the effect of experience, when speeds recur.

A prototype, not a proof. K landing weights, each with its own speeds, occur at
random over n flights. One use per flight; today's speeds are recalled one step later,
from CogLib's activation memory (decay 1). The cue either matches every row of the
table alike ("today's speeds") or matches today's row and discounts each other row by
mu ("by weight"; mu = 0: other rows excluded). Averages over random histories, in
floating point.

Run: python3 Cockpit/analysis/cue_table.py
"""
import random
K, THETA, RUNS = 10, 0.5, 2000
NS = (1, 3, 10, 30, 100, 300)

def recall(hist, mu):
    n, today = len(hist), hist[-1]
    own = sum(1 / (n - t) for t, w in enumerate(hist) if w == today)
    other = sum(1 / (n - t) for t, w in enumerate(hist) if w != today)
    return own / (THETA + own + mu * other)

random.seed(1995)
print(f"K={K} weights, theta={THETA}, {RUNS} histories")
print("flights      " + "".join(f"{n:>8d}" for n in NS))
rows = {}
for name, mu in (("today (mu=1)", 1), ("mu=1/2", .5), ("mu=1/10", .1), ("weight (mu=0)", 0)):
    rows[mu] = [sum(recall([random.randrange(K) for _ in range(n)], mu) for _ in range(RUNS)) / RUNS for n in NS]
    print(f"{name:13s}" + "".join(f"{p:8.3f}" for p in rows[mu]))
for q in (.25, .5, .75):
    print(f"{int(q*100)}% by today  " + "".join(f"{q*a+(1-q)*b:8.3f}" for a, b in zip(rows[1], rows[0])))
