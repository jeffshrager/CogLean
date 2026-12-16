# Cockpit: Hutchins's claims and their status

Hutchins (1995), *Cognitive Science* 19, 265–288. "Distance" is as in `EXPLANATORY_AUDIT.md`.

| Claim | Page | Status | Theorem | Distance |
|---|---|---|---|---|
| Individual memory explains why the system must have so many parts outside the pilots | 286 | **Proved**, for long delays without rehearsal | `recall_fades`, `crew_fades`, `device_beats_pilots` | derived |
| A set bug is much less likely to "forget" than a pilot | 285–286 | Device half true by definition; pilot half proved | `device_endures`, `recall_fades` | definitional / derived |
| Speech is ephemeral | 277, 285 | By definition | `speech_fades` | definitional |
| Checks may refresh a pilot's memory | 278 | Proved | `seeing_raises` | derived |
| Bugs don't enhance the pilot's memory; they change the task | 282–283 | Proved: same calls by another route | `routes_agree`, `misrecall_wrong_call` | close |
| The salmon bug's width serves as a yardstick | 283–285 | Proved | `salmon_bug` | close |
| Choosing the right weight can't help but choose the right speeds | 276 | By construction | `approach` | definitional |
| The card's weight is a ground for deciding whether the wrong card was chosen | 276 | Proved, if the indicator is right and the check is done | `upstream_check`, `indicator_blind` | derived |
| Posting the card gives the information a new path and supports redundant processing | 276 | Proved | `posted_beats_spoken` | derived |
| Demands on memory depend on the order of reading and setting | 280–281 | One instance | `interleaving_safer` | instance |
| Redundant representation, processing and checking make the system robust | 286 | **Qualified**: only against errors made after the paths part | `agreeing_error_le`, `shared_source_blind`, `crosscheck_floor` | derived |
| Effort is shifted to low-workload phases | 285 | Not modelled | | |
| The pilot not flying turns a visual task into an auditory one | 279, 283 | Not modelled | | |

## Beyond Hutchins

- **Prediction** (`experience_diverges`): the more flights, the worse a pilot's unaided recall of today's speeds, and the better the reading of bugs. It could be tested with pilots of differing experience asked for today's speeds with the dial covered. It fails if pilots cue by weight (C3).
- **Prediction** (`telling_couples`): a pilot who hears a value before checking it against memory will miss more errors than one who commits first.
- **Readback** (`readback_blind`): reading back what was heard checks the hearing, not the original reading.
