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
| C3 | **The cue for today's speeds does not tell flights apart.** | the same | **The one to check.** A pilot who cues by gross weight could learn the table; then earlier flights need not interfere (`separated_recall`). |
| C4 | A bug's meaning is the same on every flight. | `meaning_recall` | Good, within one airplane type. |
| C5 | Given the source, pilots slip independently. | `agreeing_error_le`, `upstream_check` | Doubtful where the card itself invites an error, such as a hard-to-read digit. |
| C6 | Pilots recall independently. | `device_beats_pilots` | Not essential: the bound adds their chances. |
| C7 | The checks are actually done, and done correctly. | `upstream_check` | Often false: in altitude deviations, checks are what distraction removes first (Palmer, Hutchins et al. 1993, NASA TM 108788). |

## Idealizations

- Decay is 1, as in CogLib's `Act` (exact rationals); ACT-R's usual value is 0.5. Not re-proved for other rates.
- One use per flight, tested one step after the last.
- Recalling a value is not itself counted as a use.
- The theorems on delay and experience are asymptotic. They say there is a delay, or a number of flights, not that 25 minutes or 100 flights is enough. No parameter is fitted.

## Not modelled

Workload and the shifting of effort to quiet periods (p. 285); visual against auditory resources (p. 277); altitude clearances, expectations between crew members and intersubjectivity (Hutchins & Klausen); gesture and space (Hutchins & Palen 1997); communication among networks (*Cognition in the Wild*, ch. 5).
