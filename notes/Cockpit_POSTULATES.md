# Cockpit: postulates, conditions, idealizations

Pages are from Hutchins (1995), *Cognitive Science* 19, 265–288, unless noted.

## Postulates

| | Statement | Source | In Lean |
|---|---|---|---|
| P1 | A pilot's memory is activation memory: use raises activation, time lowers it, stored items compete, and retrieval can fail. | Not Hutchins: he leaves the "duration or quality of these memories" open (p. 281). ACT-R, via CogLib. | `recallMedium`, `Pilot` |
| P2 | A set device (bug, posted card) holds its value over time. Reading it may err. | pp. 276–277, 285–286 | `device` |
| P3 | Speech can be taken in only when produced. | pp. 277, 285 | `speech` |
| P4 | The card is chosen by weight and carries its weight and speeds together. | p. 276 | `approach` |
| P5 | The bugs are set either from the posted card or from the spoken values. | p. 277 | `fromCard`, `fromSpeech` |
| P6 | Checks compare bug with bug, bug with card (p. 274), and card weight with indicated weight (p. 276). | pp. 274, 276 | `bugChecks`, `weightCheck` |
| P7 | With bugs set, the call depends on the region the needle is in, not on numbers. | pp. 281–282 | `callByPosition` |

## Conditions

| | Statement | Where used | How secure |
|---|---|---|---|
| C1 | No rehearsal during the delay. | `recall_fades`, `device_beats_pilots` | Doubtful in full: there are "ample opportunities for rehearsals" (p. 281). But looking at the card or a bug *is* using the external memory. |
| C2 | The speeds differ on every flight. | `number_recall`, `experience_diverges` | Approximate: cards come in steps of about 2,000 lb (p. 271), so values repeat over a career. |
| C4 | A bug's meaning is the same on every flight. | `meaning_recall` | Good, within one airplane type. |
| C5 | Given the source, pilots slip independently. | `agreeing_error_le`, `upstream_check` | Doubtful where the card itself invites an error, such as a hard-to-read digit. |
| C6 | Pilots recall independently. | `device_beats_pilots` | Not essential: the bound adds their chances. |
| C7 | The checks are actually done, and done correctly. | `upstream_check` | Often false: in altitude deviations, checks are what distraction removes first (Palmer, Hutchins et al. 1993, NASA TM 108788). |

## Open empirical question: the cue (C3)

What does a pilot use as a cue when recalling today's speeds? Nothing here settles it, so it is a parameter (the probe `x` of `number_recall` and `separated_recall`; `Pilot.cue`), not an assumption. Decided 2026-12-15: leave it open and say so.

- **Doesn't depend on it:** `device_beats_pilots` (each pilot has their own cue) and everything in `CrossCheck`.
- **Depends on it:** `experience_diverges`, which is for a cue that fits every flight alike.
- **The possibilities** ("today's speeds", by weight, partly by weight) when weights recur: simulated, not proved, in `Cockpit/analysis/cue_table.py`. With experience, recall falls for the first and rises for the second.
- **What would tell them apart:** the direction of the effect of experience, and the errors (speeds from recent flights, or for neighbouring weights). Asking pilots is a start.
- **A mixture** of pilots can average to a flat line, and so can one kind of pilot with a partial cue. Look at individuals.

## Idealizations

- Decay is 1, as in CogLib's `Act` (exact rationals); ACT-R's usual value is 0.5. **Lifted in `ACTR/cockpit_real` (2026-12-18)**, with decay δ and noise temperature t free:
  - delay (fading) and seeing/telling hold at every δ > 0, t > 0;
  - experience needs conditions: recall of today's number goes to 0 only if δ/t ≤ 1 (otherwise it levels off at `1/(θ + ζ(δ/t))`), and a meaning becomes certain only if δ ≤ 1. With δ = 0.5 the boundary is ACT-R noise s ≈ 0.354, inside the range modellers use.
  - Not yet lifted: the crew and device theorems (`crew_fades`, `device_beats_pilots`) for general δ; they follow from per-pilot fading by the same union bound.
- One use per flight, tested one step after the last.
- Recalling a value is not itself counted as a use.
- The theorems on delay and experience are asymptotic. They say there is a delay, or a number of flights, not that 25 minutes or 100 flights is enough. No parameter is fitted.

## Not modelled

Workload and the shifting of effort to quiet periods (p. 285); visual against auditory resources (p. 277); altitude clearances, expectations between crew members and intersubjectivity (Hutchins & Klausen); gesture and space (Hutchins & Palen 1997); communication among networks (*Cognition in the Wild*, ch. 5).
