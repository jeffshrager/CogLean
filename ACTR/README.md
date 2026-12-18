# ACTR

ACT-R results that need real numbers, and the bridge from CogLib's rational
statements to their real-valued forms. This is the only package that uses
Mathlib (pinned to `v4.35.0`); CogLib stays core-only. After cloning, run
`lake exe cache get` here before `lake build`, or Mathlib will be compiled
from source.

| Module | What it proves |
|---|---|
| `ACTR/PowerLaw` | CogLib's scale invariance (`Phenomena.ScaleRatio`) agrees with its real form (`scaleRatio_iff_cast`); `a · n^(-b)` is scale-invariant with ratio `k^(-b)` (`rpow_scaleRatio`); conversely, scale invariance at doubling with ratio `r` is a power law on the doubling grid with exponent `-log₂ r` (`powerLaw_of_scaleRatio`); CogLib's `power a m` is the real power law (`power_cast`); ACT-R's spaced-practice curve with any decay (`spacedR`), which at decay 1 is CogLib's `Act.spaced` (`spaced_cast`) |
| `ACTR/activation_real` | ACT-R's declarative memory with every parameter free: base level `Σ (now-u)^(-decay)`, chunk weight `B^(1/t) · μ^m` (temperature `t = √2 s`, `μ = e^(-P/t)`), blank weight `θ = e^(τ/t)`. **Left alone, recall fades toward a blank at every decay and noise** (`recall_fades_at_every_decay`); **seeing an item raises it and lowers every rival, at every decay and noise** (`seeing_raises_recall`, `seeing_lowers_rivals`). Written in the literate-lean style (lowercase names). |
| `ACTR/Decay` | with decay `0 ≤ d < 1`, `Σ_{k ≤ n} k^(-d)` lies between integrals of `x^(-d)` (`baseSpaced_bounds`) and grows like `(n+1)^(1-d)/(1-d)` (`baseSpaced_div_tendsto`); the doubling ratio of latency tends to `2^(-(1-d))` (`spacedR_doubling_tendsto`); **so spaced practice is approximately a power law with exponent `1 - d`**, to within any tolerance beyond some trial (`spacedR_approx_powerLaw`). At decay 1 the same mechanism is logarithmic (`Act.spaced_not_powerLaw`, CogLib). |

## `cockpit_real`: the cockpit with ACT-R's full parameters

A second library in this workspace (it requires `Cockpit` by path, and shares the
workspace's Mathlib). Prototype: `python3 ACTR/analysis/cockpit_real_check.py`.

| Module | What it proves |
|---|---|
| `cockpit_real/experience` | recall of today's number on flight `n` is `1 / (θ + Σ_{i≤n} i^(-δ/t))`, and of a bug's meaning `B^(1/t) / (θ + B^(1/t))` with `B = Σ_{i≤n} i^(-δ)`. Four regimes: **today's number vanishes iff δ/t ≤ 1** (`number_recall_vanishes`); otherwise it levels off at `1/(θ + ζ(δ/t)) > 0` (`number_recall_levels_off`); **a meaning becomes certain if δ ≤ 1** (`meaning_recall_becomes_certain`), and otherwise levels off below 1 (`meaning_recall_levels_off`). With ACT-R's δ = 0.5 the boundary is noise s ≈ 0.354. |
| `cockpit_real/bridges` | at δ = t = 1 the real chance is CogLib's rational probability, cast (`chance_is_the_rational_chance`, for memories with one chunk per item); Cockpit's `number_recall`, `meaning_recall`, fading and `seeing_raises` follow from the real theorems (`number_recall_agrees`, `meaning_recall_agrees`, `rational_recall_fades`, `rational_seeing_raises`). |
