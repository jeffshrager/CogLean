# Proposal: A state-dependent confidence criterion as a bridge between strategy choice and Behavioral Activation

*CogLean note, 6 December 2026*

## 1. The question

Jeff Shrager asked, after reading John Britton's Lean formalization of
Behavioral Activation ([BA-Core-Lean](https://github.com/jcbritton23/BA-Core-Lean)):

> Could the CC in the Siegler and Shrager model accord with some parameter in
> Britton's model, such as targetEnergy?

On a first pass the answer was no. The confidence criterion is a threshold that
gates a choice, and `targetEnergy` is not a threshold. Jeff then pointed out
that the criterion need not be fixed:

> But ... there could be an individual setting for the mean of CC per person
> per event that comes from the person's [state].

On that reading the answer is yes, and the correspondence is useful. It gives
Britton's model a choice point it currently lacks, it gives the
strategy-choice model a reason for the criterion to move, and it predicts
something about avoidance that can be tested in data. This note describes the
two models, explains why the first answer was no and the second is yes, and
proposes a concrete extension.

## 2. The two models

### 2.1 Strategy choice in CogLean (Siegler & Shrager 1984)

Children solving simple addition problems sometimes retrieve an answer and
sometimes put up their fingers or count them. On each problem, how often they
use overt strategies, how often they err, and how long they take are closely
related. The distributions-of-associations model explains all three with one
variable: the distribution of associative strengths between the problem and its
possible answers. No separate judgment of difficulty is needed.

CogLean states the model as six postulates (`StrategyChoice/Postulates.lean`).
The two that matter here are:

- **A2.** On each trial the child sets a *confidence criterion* and a *search
  length* (p. 239).
- **A3.** An answer is retrieved with probability proportional to its strength.
  It is stated if its strength exceeds the criterion. Otherwise retrieval is
  repeated, up to the search length (p. 240). If nothing is stated, the child
  falls back to the backup strategies: fingers, then counting fingers.

Learning (A6) strengthens whatever answer is stated, and correct answers twice
as much. A child who says the wrong thing often enough comes to believe it.

The confidence criterion therefore controls the tradeoff between speed and
accuracy. A low criterion lets weakly held answers through: fast, cheap, and
error-prone. A high criterion sends the child to effortful backup strategies
more often. In the chapter's simulation the criterion is not a fixed property of
the child. It is drawn at random on each trial (p. 273, item 2). Siegler's later
work on individual differences ("good students," "not-so-good students,"
"perfectionists") reads naturally as differences in where that distribution of
criteria is centred.

CogLean proves the general retrieval results once, in
`CogLib/Process/SampledRetrieval`, for any answers, strengths, criterion and
search length. With `R` the chance that one search finds an answer above the
criterion, retrieval is exhausted with probability `(1-R)^n` (`Cog.prob_exhausted`).
The share of stated answers with any given property does not depend on the
search length (`Cog.stated_share`). The phenomena are proved in
`StrategyChoice/Phenomena.lean`. Among them, errors on counting trials are
unaffected by the distribution of associations (`counting_error_share`), and
making a distribution more peaked can *raise* overt strategy use
(`peaking_can_raise_overt_use`), contrary to the chapter's informal claim.

### 2.2 Britton's Behavioral Activation model (BA-Core-Lean)

Behavioral Activation (BA) is a therapy for depression built on a behavioral
account. When activity falls, reinforcement falls with it. Mood and energy
drop, and lower mood and energy push activity down further. Pulling back brings
immediate relief, so avoidance is negatively reinforced and becomes a habit.
The therapy works by scheduling activity, especially valued or mastery-building
activity, to reverse the spiral.

Britton's `BAModel.lean` formalizes this as a deterministic dynamical system
over exact rationals. It uses core Lean only, with no Mathlib, which is the
same discipline as CogLib. A `Person` holds about thirty parameters: homeostatic
set points (`usualActivity`, `usualEnergy`, …), reinforcement weights, and rates.
A `State` holds nine variables: activity, valence, energy, anhedonia, strain,
demand, starting effort, repetitions, and `pullbackTendency`. On each step,
every variable moves halfway toward a *target* computed from the current state.
For energy:

```lean
def targetEnergy (p : Person) (s : State) (q : ActivityQuality) : Rat :=
  p.usualEnergy
    - p.energyFromDeficit * reinforcementDeficit p s q
    + p.arousalFromOveractivity * highExcess p s.activity
    - p.fatigueFromStrain * s.strain
    + restEnergyRecovery p s
```

Britton proves fourteen properties for all valid people and states. For
example, a valid baseline is a fixed point; pulling back works as rest when the
person is depleted and as avoidance when demand is unresolved; routine practice
lifts activity; and the dynamics never diverge. He also tests the model against
five open longitudinal datasets.

One design decision matters most here. The model is deliberately
*single-track*. There is no branch between "engage" and "pull back." Pullback is
simply activity below the usual level, `max 0 (usualActivity - activity)`, and
it varies continuously.

## 3. Why the first answer was no

The confidence criterion is a threshold that selects between routes.
`targetEnergy` is a moving set point: it is recomputed from the state on every
step, and energy relaxes toward it. Nothing in Britton's model compares a
strength against it, and nothing selects a route.

The thresholds the model does have are of other kinds. `disruptionThreshold`
is a genuine gate: once `pullbackTendency` passes it, demand begins to grow.
But it gates a consequence in the world, not a choice the person makes.
`comfortBand` and `demandTolerance` are hinges (`max 0 (x - θ)`) that mark where
costs begin. Because the model is single-track, there is nowhere for a
criterion to act.

## 4. Why the second answer is yes

If the criterion is drawn on each event from a distribution whose *mean*
depends on the person's state, the mismatch in kind disappears. The mean is a
state-dependent quantity, as `targetEnergy` is, and the draw is a per-event
threshold, as A2 requires. This changes the model very little: A2 already sets
the criterion per trial, and the simulation already draws it at random. The
proposal adds only that the mean has a cause.

Energy is a natural cause, and there are two ways to connect it:

- tie the mean to `s.energy`, current depletion, which makes the criterion
  *reactive*;
- tie it to `targetEnergy p s q`, where energy is heading. This already includes
  reinforcement deficit, strain and rest, so the criterion becomes
  *anticipatory* and moves as soon as the reinforcement drought begins.

### 4.1 The structural fit

Two of Britton's mechanisms already look like strategy-choice mechanisms.

- **Avoidance as an answer that gets stated.** `pullbackTendency` grows by
  `reinforceRate * pullbackRelief` whenever the person pulls back, just as A6
  strengthens whatever answer is stated, right or wrong. Avoidance is
  strengthened by being "said."
- **Routine as the move from counting to retrieval.** Practice moves
  `startingEffort` from `baselineEffort` toward `minEffort` and counts
  `repetitions`. Repeated use of the effortful route builds the associations
  until the cheap route takes over. Britton currently adds this linearly
  (`routineLift * routineBenefit` inside `targetActivity`), with no threshold.

So the BA situation can be cast as sampled retrieval over *behavioral
responses* in place of sums. The candidate responses are the scheduled activity
and withdrawal, and perhaps others. Their strengths come from routine strength
and `pullbackTendency`. A response that clears the criterion is enacted
habitually. Otherwise the person falls back to effortful initiation, whose
success depends on energy. `Cog.search` is already generic over answers, so the
CogLib machinery applies as it stands.

## 5. Proposal

### 5.1 The extension

Add a criterion to Britton's model in his own style: exact rationals, and
randomness supplied from outside through `StepEvents`, where his other external
inputs already live:

```lean
structure StepEvents where
  ...
  ccNoise : Rat := 0

def ccMean (p : Person) (s : State) (q : ActivityQuality) : Rat :=
  p.ccBase + p.ccFromEnergy * (targetEnergy p s q - p.usualEnergy)

def cc (p : Person) (s : State) (q : ActivityQuality) (ev : StepEvents) : Rat :=
  ccMean p s q + ev.ccNoise
```

Then replace the linear routine term with a two-route step. The habitual route
is retrieval over response strengths at criterion `cc`. The effortful route is
initiation scaled by energy.

### 5.2 The empirical commitment

The sign of `ccFromEnergy` is the theory's commitment, and the two signs
predict different things.

- **Depletion lowers the criterion.** The most strongly associated response gets
  through. When `pullbackTendency` is strong, that response is withdrawal.
  Depletion lets the habit through, which gives a mechanism for the BA
  avoidance spiral.
- **Depletion raises the criterion.** Nothing clears the bar, so the effortful
  route is taken, and it fails under depletion. The result is indecision and
  abandoned attempts rather than withdrawal.

Experience-sampling data such as Fisher et al. (2017), which Britton already
uses, could tell these apart: under depletion, does withdrawal rise, or do
started-and-abandoned activities?

### 5.3 Theorems to aim for

- **Inherited results.** CogLib's retrieval theorems hold for any criterion,
  so they hold for each draw. For example, the share of habitual responses
  that are withdrawal does not depend on search length (`Cog.stated_share`).
- **An avoidance-capture theorem.** If `pullbackTendency` exceeds a bound and
  the energy deficit is at least `d`, withdrawal clears the criterion for every
  noise value within `ε`. This is quantified over noise, in the same way
  Britton's theorems are quantified over people.
- **An analogue of the counting result.** Outcomes on the effortful route are
  unaffected by the habit strengths, mirroring `counting_error_share`. If this
  holds, it is a nonobvious prediction for BA. If it fails, the failure tells
  us where the analogy breaks.
- **Peaking.** Whether concentrating strength on the scheduled activity can,
  as in `peaking_can_raise_overt_use`, sometimes *increase* reliance on effortful
  initiation. That would be a counterintuitive consequence for therapy.

## 6. Costs and open questions

- **It breaks the single-track design.** A real choice point is exactly what
  Britton set out to avoid. That is the substantive difference between the
  frameworks, and the reason the comparison is worth making. A version
  that keeps a single track, for example averaging over the criterion
  distribution to get a continuous expected activity, may recover his
  theorems as a limit.
- **The timescale is not settled.** The criterion in the strategy-choice model
  is set per problem. In BA the unit of time is a step of hours or days. Is the
  criterion set once per step, or per opportunity to act within a step?
- **There is no direct measure of strength.** The strategy-choice model reads
  strengths from children's answers when fingers are forbidden. Nothing comparable
  exists for behavioral responses. Strengths would have to be fitted or proxied,
  for example by the frequency of withdrawal when activity is unscheduled.
- **The packaging is compatible.** Both projects are core Lean on `Rat`, which
  makes a shared package plausible. BA-Core-Lean pins Lean 4.36; CogLean is on
  4.35.

## 7. Next steps

1. Write the two-route BA step in a Python prototype with exactly the same
   semantics, and check that both signs of `ccFromEnergy` produce the spiral
   at all.
2. If they do, state the extension in Lean as a CogLean theory that requires
   CogLib, reusing `Cog.search` for the habitual route.
3. Prove the avoidance-capture theorem and try the counting analogue.
4. Write to Britton with the proposal and the sign question, which needs a
   clinical answer as much as a formal one.
