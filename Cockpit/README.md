# Cockpit: why the memory is outside the pilots

Edwin Hutchins argued that a cockpit, not a pilot, is what remembers the landing speeds: a card chosen by weight, "speed bugs" slid around the airspeed dial, two pilots checking each other. A theory of individual memory, he wrote, explains "not how this system works, but why this system must contain so many components" outside the pilots (p. 286). This package takes that sentence as a conjecture and proves versions of it from CogLib's theory of memory.

Hutchins, E. (1995). How a cockpit remembers its speeds. *Cognitive Science*, 19, 265–288.

```sh
cd Cockpit && lake build                  # builds CogLib, then this package; core Lean only
python3 Cockpit/analysis/cockpit_check.py # from the repo root: the exact-fraction prototype
```

## What is proved

**Delay.** Leave a value unrehearsed and, whatever the history, the chance of recalling it falls toward zero (`recall_fades`). Adding pilots doesn't help (`crew_fades`). So any device that holds the value and can be read at all is, after long enough, more reliable than the chance that *anyone* in the crew remembers (`device_beats_pilots`).

**Experience.** The speeds change from flight to flight; what each bug means does not. With enough flights, recall of today's numbers falls below any level, while recall of the meanings rises toward certainty (`experience_diverges`). The bug doesn't improve the pilot's memory. It swaps a task that experience harms for one that experience helps. This is a prediction; Hutchins doesn't state it. It needs the pilot's cue not to tell one flight from another (`separated_recall` shows why).

**With ACT-R's full parameters.** This package fixes decay at 1 and the noise so that weights are rational. `Cockpit/real/` lifts that: fading and seeing hold at every decay and noise, but the experience prediction has a boundary. Today's number is lost without limit only if decay/temperature ≤ 1; with ACT-R's usual decay 0.5 and low noise (s < 0.354), recall levels off instead (about 0.25 at s = 0.25). At decay = temperature = 1 the real theorems reduce to the ones here (`Cockpit/real/cockpit_real/bridges.lean`). It is a separate Lake package so that this one stays core-only; it requires Mathlib, but shares the copy downloaded in `ACTR/` (`packagesDir`), so run `lake exe cache get` in `ACTR/` first. Prototype: `python3 Cockpit/analysis/cockpit_real_check.py`.

**The same answer by another route.** Seeing which region of the dial the needle is in gives the same call as recalling the speeds and comparing numbers (`routes_agree`).

**Cross-checks.** A check between two copies catches what went wrong after their paths parted, and nothing from before.
- Two pilots working from the posted card are both wrong and alike with chance at most ε² (`agreeing_error_le`).
- If one sets the bugs from what the other says, both dials carry the same misreading (`spoken_route_couples`, `posted_beats_spoken`).
- A wrong card, faithfully copied, passes every check of bugs and card (`shared_source_blind`), which puts a floor under cross-checking (`crosscheck_floor`).
- Comparing the card's weight with the fuel quantity indicator removes that floor (`upstream_check`), unless the indicator is wrong too (`indicator_blind`).

**Telling.** Telling a colleague a value makes them more likely to recall it and less likely to recall anything else, whether or not it is right (`telling_couples`). Repair and contagion are one mechanism.

**Setting the bugs.** On the card of Hutchins's Fig. 1, reading and setting one speed at a time is safer than holding all four (`interleaving_safer`). This is one instance, not a general theorem.

## Layout

| File | Contents |
|---|---|
| `Cockpit/Media.lean` | Media and two laws, enduring and fading |
| `Cockpit/Delay.lean` | Fading memory, crews, devices; seeing a value again |
| `Cockpit/Experience.lean` | Recalling numbers against reading bugs, over flights |
| `Cockpit/SpeedTask.lean` | The card, the dial, the two routes to a call |
| `Cockpit/CrossCheck.lean` | Paths of information, and what each check can catch |
| `Cockpit/Slips.lean` | Setting four bugs from memory |
| `Cockpit/Coupling.lean` | What being told does to one's own check |

The paper: `paper/paper.pdf` (first draft; `make` in `paper/` rebuilds it).

How the Lean works: `guide/guide.pdf`, a short hacker's guide followed by a lecture that goes through the definitions, proves each main theorem by hand, and shows how the Lean does it. `make` in `guide/` rebuilds it, taking the Lean excerpts and line numbers from the source; `guide/worked_examples.py` recomputes its numbers.

Postulates, conditions and idealizations: `notes/Cockpit_POSTULATES.md`. Hutchins's claims and their status: `notes/Cockpit_CLAIMS.md`.
