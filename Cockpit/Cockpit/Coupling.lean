/-
Coupling: telling a colleague a value changes what they can check.

A pilot can check a value against their own memory of it. Being told the
value first is itself an event in that memory. So telling does two things by
one mechanism:
* if the value told is right, it repairs the hearer's memory;
* if it is wrong, it makes the hearer more likely to "remember" the error,
  and less likely to remember what was right.

This is a possible basis in memory for what Palmer, Hutchins et al. (1993)
report of expectations in altitude deviations: they let crews recover
degraded information, and also reconstruct wrong information.

Postulate: activation memory, with a positive failure weight.
-/

import Cockpit.Experience

namespace Cog.Cockpit

open Dist Cog.Act

/-- **Telling couples the checker to the teller.** Let `right` and `told` both
be in a pilot's memory, with some chance of recall. After hearing `told`, the
pilot is more likely to recall it, so a check of `told` against memory passes
more often; and less likely to recall `right`, so the check catches the
error less often. Nothing here asks whether `told` is true: the same theorem
describes repair, when it is. -/
theorem telling_couples (P : ActParams) (hμ : 0 ≤ P.mu) (hθ : 0 < P.theta) (s : ActState)
    (h1 : 1 ≤ s.now) (cue told right : Item) (hne : right ≠ told) (times : Nat) (ht : 1 ≤ times)
    (hB : 0 < baseOf s told)
    (h2 : 0 < prob (retrieve P s cue) (· == some told))
    (h3 : 0 < prob (retrieve P s cue) (· == some right)) :
    prob (retrieve P s cue) (· == some told) <
        prob (retrieve P (rehearse s told times) cue) (· == some told) ∧
      prob (retrieve P (rehearse s told times) cue) (· == some right) <
        prob (retrieve P s cue) (· == some right) :=
  ⟨seeing_raises P hμ hθ s h1 cue told times ht hB h2,
    seeing_lowers_others P hμ hθ s h1 cue told right hne times ht hB h2 h3⟩

/-- **A value never met before can be "remembered" once told.** Before, memory
can't return it at all, so a check against memory can't confirm it; after,
it can. -/
theorem telling_plants (P : ActParams) (hμ : 0 < P.mu) (hθ : 0 < P.theta) (s : ActState)
    (hs : (s.chunks.map Chunk.code).Nodup) (cue told : Item)
    (hnew : told ∉ s.chunks.map Chunk.code) :
    prob (retrieve P s cue) (· == some told) = 0 ∧
      0 < prob (retrieve P (study s told) cue) (· == some told) := by
  constructor
  · have : s.chunks.filter (fun c => c.code == told) = [] := by
      rw [List.filter_eq_nil_iff]
      intro c hc he
      exact hnew (by simp at he; rw [← he]; exact List.mem_map_of_mem hc)
    rw [prob_retrieve, strengthIn_eq_count]
    simp only [weight, this, List.map_nil, List.sum_nil, Rat.mul_zero, Rat.div_def, Rat.zero_mul]
  · have hnd : ((study s told).chunks.map Chunk.code).Nodup := by
      rw [study_fresh s told hnew]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨hs, by simp, ?_⟩
      intro a ha b hb e
      simp at hb; subst hb; subst e; exact hnew ha
    have hc : (⟨told, [s.now]⟩ : Chunk) ∈ (study s told).chunks := by
      rw [study_fresh s told hnew]; simp
    have hw := strengthIn_of_nodup P _ cue hnd _ hc
    have hnow : (study s told).now = s.now + 1 := rfl
    rw [prob_retrieve, hw]
    simp only [chunkWeight, hnow, baseWeight_last, Rat.one_mul]
    have hT := theta_le_total P (by grind) hθ (study s told) cue
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.pow_pos hμ) (Rat.inv_pos.mpr (by grind))

/-- **An instance.** The right speed and a wrong one were each met once, the
right one later. Before being told, the pilot recalls the right one more
often; after hearing the wrong one twice, the wrong one. -/
theorem telling_values :
    let P : ActParams := ⟨[0], 1 / 2, 1 / 10⟩
    let right : Item := [true, false]
    let wrong : Item := [true, true]
    let s := study (study ⟨0, []⟩ wrong) right
    let told := rehearse s wrong 2
    prob (retrieve P s [true]) (· == some wrong) < prob (retrieve P s [true]) (· == some right) ∧
      prob (retrieve P told [true]) (· == some right) < prob (retrieve P told [true]) (· == some wrong) := by
  decide +kernel

end Cog.Cockpit
