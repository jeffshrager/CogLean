# The confidence criterion in Britton's Behavioral Activation model

Note on whether Siegler & Shrager's confidence criterion (CC) has a counterpart in
J. C. Britton's Lean formalization of Behavioral Activation
([BA-Core-Lean](https://github.com/jcbritton23/BA-Core-Lean), `BAModel.lean`).

## Not as a fixed parameter

In the strategy-choice model the CC is a threshold that gates a choice: a
retrieved answer is stated if its associative strength exceeds the CC;
otherwise retrieval repeats up to the search length and then falls back to a
backup strategy (`Cog.search` in `StrategyChoice/`). It trades speed against
accuracy.

`targetEnergy` is a different kind of quantity. It is recomputed from the state
on every step (usual energy, minus lost reinforcement, plus arousal from
overactivity, minus strain, plus rest recovery) and energy moves halfway toward
it (`moveHalf`). It is a moving set point, not a threshold, and nothing in the
model compares a strength against it to choose a route.

The only true gate in BA-Core-Lean is `disruptionThreshold`, a per-person
threshold on the learned `pullbackTendency` that switches how demand evolves.
`comfortBand` and `demandTolerance` are soft thresholds (hinges in
`max 0 (x - θ)`) where costs begin. None of them selects a response. The model
is deliberately single-track (no engage/pause branch), so it has no place for a
CC to act.

## As a per-event draw with a state-dependent mean

The CC was never fixed in the original model either: the simulation draws it
at random on each trial (p. 273, item 2; see `StrategyChoice/Postulates.lean`).
Let the per-event CC be drawn around a person-specific mean that depends on the
person's state. Then the mismatch disappears, and energy is a natural driver
of the mean:

- `s.energy` (current depletion) makes the CC reactive;
- `targetEnergy p s q` (where energy is heading, already folding in
  reinforcement deficit, strain and rest) makes it anticipatory: the criterion
  moves as soon as the reinforcement drought begins.

The direction of the dependence is an empirical commitment:

- **Low energy lowers the CC.** The most strongly associated response gets
  through. If `pullbackTendency` is strong, that response is withdrawal:
  depletion lets the habit through, a mechanism for the BA avoidance spiral.
- **Low energy raises the CC.** Nothing clears the bar, the effortful route is
  taken and fails under depletion: indecision rather than avoidance.

These predict different signatures in experience-sampling data (e.g. Fisher et
al. 2017): more withdrawal versus more abandoned attempts.

## Correspondences that make the bridge natural

- `pullbackTendency` grows by `reinforceRate * pullbackRelief` whenever the
  person pulls back, as associative strength grows for whatever answer is
  stated, right or wrong: avoidance is strengthened by being "said".
- Routine practice moves `startingEffort` from `baselineEffort` toward
  `minEffort` and counts `repetitions`, as use of the backup strategy builds the
  associations until retrieval takes over. The CC would gate the habitual route
  on routine strength; at present `routineLift * routineBenefit` enters
  `targetActivity` linearly, with no threshold.

## Sketch in Britton's style

Keeping the model exact and deterministic, the draw goes into `StepEvents` with
his other external inputs:

```lean
structure StepEvents where
  ...
  ccNoise : Rat := 0

def ccMean (p : Person) (s : State) (q : ActivityQuality) : Rat :=
  p.ccBase + p.ccFromEnergy * (targetEnergy p s q - p.usualEnergy)

def cc (p : Person) (s : State) (q : ActivityQuality) (ev : StepEvents) : Rat :=
  ccMean p s q + ev.ccNoise
```

Theorems stay universally quantified, now over noise as well; for example:
with `pullbackTendency` above some bound and energy deficit at least `d`, the
avoidant response clears the CC for every noise value within `ε`.

The cost is a real choice point between a habitual and an effortful route,
which breaks the single-track design. That is the substantive difference
between the two frameworks, and the most interesting place to compare them.
