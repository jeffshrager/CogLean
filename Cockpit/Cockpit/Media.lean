/-
Media: what can hold a representation, inside a head or outside it.

A medium is written, time passes, and it is read. Hutchins (1995, pp. 285-286)
compares the cockpit's media by how long what they hold endures: printed
cards and set speed bugs endure, speech "endures only in its production", and
a pilot's memory lasts an unknown time. Here those are two laws, stated
without mechanism, and instances that have them.

* `Endures`: time alone changes nothing that can be read.
* `FadesFrom`: left alone for long enough, the chance of reading any given
  value falls below every positive level.
* `device_endures`, `speech_fades`: definitional, since these media are
  defined by how they behave in time.
* Activation memory is a medium too (`recallMedium`). That it fades is not
  definitional; it is proved in `Cockpit/Delay`.
-/

import CogLib.Memory.Activation

namespace Cog.Cockpit

open Dist

/-- A medium: writing a value, letting time pass, and reading. -/
structure Medium (S V : Type) where
  write : S → V → S
  wait : Nat → S → S
  read : S → Dist (Option V)

variable {S V : Type}

/-- The chance of reading `v` after a delay `d`. -/
def Medium.pRead [BEq V] (M : Medium S V) (s : S) (v : V) (d : Nat) : Rat :=
  prob (M.read (M.wait d s)) (· == some v)

/-- **Endurance.** Time alone changes nothing that can be read. -/
def Endures (M : Medium S V) : Prop := ∀ s d, M.read (M.wait d s) = M.read s

/-- **Fading**, from the state `s`: for any value and any positive level,
there is a delay from which on the chance of reading the value is below it. -/
def FadesFrom [BEq V] (M : Medium S V) (s : S) : Prop :=
  ∀ v, ∀ r : Rat, 0 < r → ∃ D, ∀ d, D ≤ d → M.pRead s v d < r

/-- A settable device (a speed bug, a posted card): it holds the last value
written. `look` is the reader's perception of it, which may err. -/
def device (look : V → Dist (Option V)) : Medium (Option V) V where
  write _ v := some v
  wait _ s := s
  read
    | none => Dist.pure none
    | some v => look v

/-- Speech: it can be heard only when spoken. -/
def speech (hear : V → Dist (Option V)) : Medium (Option V) V where
  write _ v := some v
  wait
    | 0, s => s
    | _ + 1, _ => none
  read
    | none => Dist.pure none
    | some v => hear v

/-- Let time pass, with no use of anything in memory. -/
def idle (d : Nat) (s : ActState) : ActState := ⟨s.now + d, s.chunks⟩

/-- A pilot's memory, probed with `x`: CogLib's activation memory. -/
def recallMedium (P : ActParams) (x : Item) : Medium ActState Item where
  write := Act.study
  wait := idle
  read s := Act.retrieve P s x

/-- A device endures, however unreliably it is read (definitional). -/
theorem device_endures (look : V → Dist (Option V)) : Endures (device look) := fun _ _ => rfl

/-- Speech fades at once (definitional). -/
theorem speech_fades [BEq V] (hear : V → Dist (Option V)) (s : Option V) :
    FadesFrom (speech hear) s := by
  intro v r hr
  refine ⟨1, fun d hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have : (speech hear).pRead s v (n + 1) = 0 := by
    simp only [Medium.pRead, speech, prob_pure]; rfl
  rw [this]; exact hr

end Cog.Cockpit
