#!/usr/bin/env python3
"""Prototype of cockpit_real: the cockpit's memory with ACT-R's full parameters.

The same semantics as the planned Lean (ACTR/ACTR/activation_real.lean), in
high-precision floating point (mpmath):

  base level of a chunk   B = sum over its uses u < now of (now - u)^(-decay)
  retrieval weight        W = B^(1/temperature) * mismatch_factor^(mismatches)
  chance of recalling y   W(y) / (blank_weight + sum of all W)

In ACT-R terms: activation A = ln B - P*m, and retrieval is a softmax of A/t, so
e^(A/t) = B^(1/t) * mu^m with mu = e^(-P/t), and the blank's weight is
theta = e^(tau/t). At decay = temperature = 1 this is CogLib's rational memory,
which check 1 confirms against Cockpit/analysis/cockpit_check.py.

It checks every closed formula that the Lean will state, on random cases, and
prints the regime table that fixes the statements of the experience theorems.

Run: python3 ACTR/analysis/cockpit_real_check.py
"""
import contextlib
import io
import os
import random
from fractions import Fraction

import mpmath as mp

mp.mp.dps = 40
random.seed(1)
HERE = os.path.dirname(os.path.abspath(__file__))

# --- the rational model, for check 1 ---
rational = {}
with contextlib.redirect_stdout(io.StringIO()):
    exec(open(os.path.join(HERE, "..", "..", "Cockpit", "analysis", "cockpit_check.py")).read(), rational)

# --- the real model. state = (now, [(item, uses)]), as in the rational prototype ---
study, study_all, wait, rehearse, mismatches = (rational[k] for k in
    ("study", "study_all", "wait", "rehearse", "mism"))
EMPTY = (0, [])


def base_level(now, uses, decay):
    return mp.fsum(mp.mpf(now - u) ** (-decay) for u in uses if u < now)  # age 0 counts 0


def chances(params, state, cue):
    """{item or None: chance}; None is a blank."""
    features, decay, temperature, blank_weight, mismatch_factor = params
    now, chunks = state
    weight = {None: mp.mpf(blank_weight)}
    for item, uses in chunks:
        weight[item] = (base_level(now, uses, decay) ** (1 / mp.mpf(temperature))
                        * mp.mpf(mismatch_factor) ** mismatches(features, cue, item))
    total = mp.fsum(weight.values())
    return {o: w / total for o, w in weight.items()}


checked = 0
def check(ok, what):
    global checked
    if not ok:
        raise SystemExit(f"FAILED: {what}")
    checked += 1

close = lambda a, b: abs(mp.mpf(a) - mp.mpf(b)) <= mp.mpf(10) ** -30 * (1 + abs(mp.mpf(b)))
random_item = lambda: tuple(random.randint(0, 1) for _ in range(3))
def random_history(length):
    return [random_item() for _ in range(length)]
def random_params():
    return ([0, 1, 2], mp.mpf(random.choice([0.2, 0.5, 1, 1.5, 2.5])),
            mp.mpf(random.choice([0.25, 0.35, 0.5, 1, 1.4])),
            mp.mpf(random.choice([0.1, 0.5, 1, 3])), mp.mpf(random.choice([0, 0.25, 0.6, 1])))
partial_sum = lambda p, n: mp.fsum(mp.mpf(i) ** (-p) for i in range(1, n + 1))

# 1. At decay = temperature = 1 the real model is the rational one.
for _ in range(300):
    hist = random_history(random.randint(1, 8))
    state = wait(study_all(EMPTY, hist), random.randint(0, 5))
    theta, mu = Fraction(random.randint(1, 9), 10), Fraction(random.randint(0, 4), 4)
    cue = random_item()
    exact = rational["retrieve"](([0, 1, 2], mu, theta), state, cue)
    real = chances(([0, 1, 2], 1, 1, mp.mpf(theta.numerator) / theta.denominator,
                    mp.mpf(mu.numerator) / mu.denominator), state, cue)
    check(all(close(real[o], mp.mpf(v.numerator) / v.denominator) for o, v in exact.items()),
          "bridge at decay 1, temperature 1")

# 2. Delay: recall after an unrehearsed delay d >= 1 is at most (uses * d^-decay)^(1/t) / theta.
for _ in range(300):
    params = random_params(); _, decay, t, theta, mu = params
    if mu > 1:
        continue
    hist = random_history(random.randint(1, 8))
    state = study_all(EMPTY, hist)
    d = random.randint(1, 40)
    for item, uses in state[1]:
        bound = (len(uses) * mp.mpf(d) ** (-decay)) ** (1 / t) / theta
        check(chances(params, wait(state, d), random_item())[item] <= bound + mp.mpf(10) ** -30,
              "delay bound")

# 3. Experience: closed forms for number and meaning recall after n flights.
for _ in range(200):
    params = random_params(); _, decay, t, theta, _ = params
    n = random.randint(1, 30)
    flights = [(1, i % 2, i // 2 % 2, i) for i in range(n)]      # all different, one shared cue bit
    cue = (1,)
    number = chances(([0], decay, t, theta, 0), study_all(EMPTY, flights), cue)[flights[-1]]
    check(close(number, 1 / (theta + partial_sum(decay / t, n))), "number recall")
    meaning = chances(([0], decay, t, theta, 0), study_all(EMPTY, [(1, 1)] * n), cue)[(1, 1)]
    B = partial_sum(decay, n) ** (1 / t)
    check(close(meaning, B / (theta + B)), "meaning recall")

# 4. Seeing (or hearing) y raises y and lowers every rival, at every decay and temperature.
for _ in range(300):
    params = random_params()
    state = study_all(EMPTY, random_history(random.randint(2, 8)))
    cue, j = random_item(), random.randint(1, 3)
    before = chances(params, state, cue)
    for y, _ in state[1]:
        after = chances(params, rehearse(state, y, j), cue)
        if before[y] > 0:
            check(after[y] > before[y], "seeing raises")
            for z, _ in state[1]:
                if z != y and before[z] > 0:
                    check(after[z] < before[z], "seeing lowers rivals")

print(f"{checked} checks passed.\n")

# 5. The regimes. With p = decay/temperature, number recall is 1/(theta + sum_{i<=n} i^-p),
#    which tends to 0 if p <= 1 and to 1/(theta + zeta(p)) if p > 1. Meaning recall tends to
#    1 if decay <= 1, and to zeta(decay)^(1/t) / (theta + zeta(decay)^(1/t)) if decay > 1.
def sum_to(p, n):                         # sum_{i<=n} i^-p, for large n
    return mp.harmonic(n) if p == 1 else mp.zeta(p) - mp.zeta(p, n + 1)

theta = 1
noises = [0.15, 0.25, 0.4, 0.5, 0.71, 1.0]          # ACT-R's s; temperature t = sqrt(2) s
print("Recall of TODAY'S SPEED after n flights (theta = 1). Columns: noise s (t = sqrt(2) s).")
print("Each cell: after 100 flights / after 10^6 flights / the limit.\n")
print("decay | " + " | ".join(f"s={s}" for s in noises))
for decay in [0.3, 0.5, 0.8, 1.0, 1.5]:
    cells = []
    for s in noises:
        t = mp.sqrt(2) * s; p = decay / t
        at = lambda n: 1 / (theta + sum_to(p, n))
        limit = 1 / (theta + mp.zeta(p)) if p > 1 else mp.mpf(0)
        cells.append(f"{float(at(100)):.2f}/{float(at(10**6)):.2f}/{float(limit):.2f}")
        # falls with experience, and stays above its limit (convergence can be very slow
        # just above p = 1, where the tail after n terms is about n^(1-p) / (p-1))
        check(at(100) > at(10**6) >= at(10**12) >= limit, "number recall falls toward its limit")
    print(f"{decay:5} | " + " | ".join(cells))

print("\nRecall of a BUG'S MEANING after n flights (theta = 1), same layout.\n")
print("decay | " + " | ".join(f"s={s}" for s in noises))
for decay in [0.3, 0.5, 0.8, 1.0, 1.5]:
    cells = []
    for s in noises:
        t = mp.sqrt(2) * s
        at = lambda n: (lambda B: B / (theta + B))(sum_to(decay, n) ** (1 / t))
        limit = mp.mpf(1) if decay <= 1 else (lambda B: B / (theta + B))(mp.zeta(decay) ** (1 / t))
        cells.append(f"{float(at(100)):.2f}/{float(at(10**6)):.2f}/{float(limit):.2f}")
    print(f"{decay:5} | " + " | ".join(cells))
print(f"\nAll {checked} checks passed.")
