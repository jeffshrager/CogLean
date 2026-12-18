/-
ACT-R's declarative memory with all of its parameters, over the reals.

CogLib's activation memory (`CogLib/Memory/Activation.lean`) is exact and
rational, and pays for it by fixing two of ACT-R's parameters: decay at 1, and
the noise at the value that makes a chunk's weight its base level. Here both
are free.

In ACT-R, a chunk used at times `u` has, at time `now`, activation
`A = ln Σ (now - u)^(-decay) - P · m`, where `m` counts the features on which it
fails to match the cue and `P` is the mismatch penalty. Retrieval is a softmax
of `A / t`, where `t` is the noise temperature (`t = √2 · s` for ACT-R's noise
parameter `s`), and a blank has the threshold `τ` in place of an activation.
Exponentiating, a chunk's weight is

  (base level)^(1/t) · μ^m,   with  μ = e^(-P/t),

and a blank's weight is `θ = e^(τ/t)`. We take `θ` and `μ` as the parameters,
so that no exponential appears in the definitions; at decay = temperature = 1
the weights are CogLib's, and `bridges.lean` proves that the
chances are too.

* `recall_fades_at_every_decay`: left alone, any memory fades toward a blank,
  whatever the decay and the noise.
* `seeing_raises_recall` and `seeing_lowers_rivals`: a use of an item makes it
  more likely to be recalled, and every other item less, whatever the decay and
  the noise.
-/

import Mathlib
import CogLib.Memory.Activation

set_option autoImplicit false

namespace cog.cockpit_real

open Cog Cog.Act Filter Topology

/-- ACT-R's retrieval parameters, with the blank's weight `θ = e^(τ/t)` and the
mismatch factor `μ = e^(-P/t)` in place of the threshold `τ` and the penalty `P`. -/
structure act_r_parameters where
  features : List Feature
  decay : ℝ
  temperature : ℝ
  blank_weight : ℝ
  mismatch_factor : ℝ

/-- `Σ (now - u)^(-decay)` over the uses `u`. A use at `now` itself has age 0
and counts 0, as in CogLib (Mathlib's `0 ^ (-decay)` is 0 for `decay ≠ 0`). -/
noncomputable def base_level
    (decay : ℝ)
    (now : ℕ)
    (uses : List ℕ)
    : ℝ
  :=
    (uses.map (fun used_at => ((now - used_at : ℕ) : ℝ) ^ (-decay))).sum

/-- A chunk's weight in retrieval: `e^(A/t) = (base level)^(1/t) · μ^m`. -/
noncomputable def chunk_weight
    (parameters : act_r_parameters)
    (now : ℕ)
    (cue : Item)
    (chunk : Chunk)
    : ℝ
  :=
    ((base_level parameters.decay now chunk.uses) ^ (1 / parameters.temperature))
      * (parameters.mismatch_factor ^ (mismatches parameters.features cue chunk.code))

/-- The weight of everything that retrieval can produce: a blank, and every chunk. -/
noncomputable def total_weight
    (parameters : act_r_parameters)
    (memory : ActState)
    (cue : Item)
    : ℝ
  :=
    parameters.blank_weight
      + ((memory.chunks.map (chunk_weight parameters memory.now cue)).sum)

/-- The weight of the chunks that hold `item`. -/
noncomputable def weight_of_item
    (parameters : act_r_parameters)
    (memory : ActState)
    (cue : Item)
    (item : Item)
    : ℝ
  :=
    ((memory.chunks.filter (fun chunk => chunk.code == item)).map
      (chunk_weight parameters memory.now cue)).sum

/-- **Retrieval**: the chance that the cue brings back `item`, its share of the total weight. -/
noncomputable def chance_of_recalling
    (parameters : act_r_parameters)
    (memory : ActState)
    (cue : Item)
    (item : Item)
    : ℝ
  :=
    (weight_of_item parameters memory cue item) / (total_weight parameters memory cue)

/-- Let time pass, with no use of anything in memory. -/
def wait_without_rehearsal
    (delay : ℕ)
    (memory : ActState)
    : ActState
  :=
    ⟨memory.now + delay, memory.chunks⟩

/-- No use lies in the future. -/
def nothing_is_in_the_future
    (memory : ActState)
    : Prop
  :=
    ∀ chunk ∈ memory.chunks, ∀ used_at ∈ chunk.uses, used_at ≤ memory.now

/-! ### Weights are never negative -/

theorem base_level_is_not_negative
    (decay : ℝ)
    (now : ℕ)
    (uses : List ℕ)
    : 0 ≤ (base_level decay now uses)
  := by
    apply List.sum_nonneg
    intro term h_term_is_in_the_sum
    obtain ⟨used_at, _, h_term_is_this_use⟩ := List.mem_map.mp h_term_is_in_the_sum
    rw [← h_term_is_this_use]
    exact Real.rpow_nonneg (Nat.cast_nonneg (now - used_at)) (-decay)

theorem chunk_weight_is_not_negative
    (parameters : act_r_parameters)
    (h_mismatch_factor_is_not_negative : 0 ≤ parameters.mismatch_factor)
    (now : ℕ)
    (cue : Item)
    (chunk : Chunk)
    : 0 ≤ (chunk_weight parameters now cue chunk)
  := by
    have base_level_part :=
      Real.rpow_nonneg (base_level_is_not_negative parameters.decay now chunk.uses)
        (1 / parameters.temperature)
    have mismatch_part :=
      pow_nonneg h_mismatch_factor_is_not_negative
        (mismatches parameters.features cue chunk.code)
    exact mul_nonneg base_level_part mismatch_part

theorem weight_of_item_is_not_negative
    (parameters : act_r_parameters)
    (h_mismatch_factor_is_not_negative : 0 ≤ parameters.mismatch_factor)
    (memory : ActState)
    (cue : Item)
    (item : Item)
    : 0 ≤ (weight_of_item parameters memory cue item)
  := by
    apply List.sum_nonneg
    intro term h_term_is_in_the_sum
    obtain ⟨chunk, _, h_term_is_this_chunk⟩ := List.mem_map.mp h_term_is_in_the_sum
    rw [← h_term_is_this_chunk]
    exact chunk_weight_is_not_negative parameters h_mismatch_factor_is_not_negative
      memory.now cue chunk

/-- The blank is always among the outcomes, so the total is at least its weight. -/
theorem the_blank_is_part_of_the_total
    (parameters : act_r_parameters)
    (h_mismatch_factor_is_not_negative : 0 ≤ parameters.mismatch_factor)
    (memory : ActState)
    (cue : Item)
    : parameters.blank_weight ≤ (total_weight parameters memory cue)
  := by
    have the_chunks_add_nothing_negative :
        0 ≤ ((memory.chunks.map (chunk_weight parameters memory.now cue)).sum)
      := by
        apply List.sum_nonneg
        intro term h_term_is_in_the_sum
        obtain ⟨chunk, _, h_term_is_this_chunk⟩ := List.mem_map.mp h_term_is_in_the_sum
        rw [← h_term_is_this_chunk]
        exact chunk_weight_is_not_negative parameters h_mismatch_factor_is_not_negative
          memory.now cue chunk
    unfold total_weight
    -- bookkeeping: θ ≤ θ + (something not negative)
    linarith

/-! ### Delay -/

/-- One use, seen from further and further away, counts for less and less. -/
theorem one_use_fades
    (decay : ℝ)
    (h_decay_is_positive : 0 < decay)
    (now : ℕ)
    (used_at : ℕ)
    (h_the_use_is_past : used_at ≤ now)
    : Tendsto
        (fun delay : ℕ => (((now + delay - used_at : ℕ) : ℝ) ^ (-decay)))
        atTop (𝓝 0)
  := by
    have the_age_grows_without_bound :
        Tendsto (fun delay : ℕ => now + delay - used_at) atTop atTop
      := by
        apply tendsto_atTop_mono (fun delay => (by omega : delay ≤ now + delay - used_at))
        exact tendsto_id
    have the_age_as_a_real_grows_without_bound :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp the_age_grows_without_bound
    exact (tendsto_rpow_neg_atTop h_decay_is_positive).comp
      the_age_as_a_real_grows_without_bound

/-- A chunk's base level, seen from further and further away, tends to 0. -/
theorem base_level_fades
    (decay : ℝ)
    (h_decay_is_positive : 0 < decay)
    (now : ℕ)
    (uses : List ℕ)
    (h_every_use_is_past : ∀ used_at ∈ uses, used_at ≤ now)
    : Tendsto
        (fun delay : ℕ => base_level decay (now + delay) uses)
        atTop (𝓝 0)
  := by
    have each_use_fades :=
      fun used_at (h_it_is_a_use : used_at ∈ uses) =>
        one_use_fades decay h_decay_is_positive now used_at
          (h_every_use_is_past used_at h_it_is_a_use)
    have the_sum_fades := tendsto_list_sum uses each_use_fades
    simpa [base_level] using the_sum_fades

/-- A chunk's weight, seen from further and further away, tends to 0. -/
theorem chunk_weight_fades
    (parameters : act_r_parameters)
    (h_decay_is_positive : 0 < parameters.decay)
    (h_temperature_is_positive : 0 < parameters.temperature)
    (now : ℕ)
    (cue : Item)
    (chunk : Chunk)
    (h_every_use_is_past : ∀ used_at ∈ chunk.uses, used_at ≤ now)
    : Tendsto
        (fun delay : ℕ => chunk_weight parameters (now + delay) cue chunk)
        atTop (𝓝 0)
  := by
    have the_base_level_fades :=
      base_level_fades parameters.decay h_decay_is_positive now chunk.uses
        h_every_use_is_past
    have one_over_temperature_is_positive : 0 < (1 / parameters.temperature) :=
      one_div_pos.mpr h_temperature_is_positive
    have the_power_fades :=
      the_base_level_fades.rpow_const (Or.inr one_over_temperature_is_positive.le)
    rw [Real.zero_rpow one_over_temperature_is_positive.ne'] at the_power_fades
    have the_weight_fades :=
      the_power_fades.mul_const
        (parameters.mismatch_factor ^ (mismatches parameters.features cue chunk.code))
    rw [zero_mul] at the_weight_fades
    exact the_weight_fades

/-- **Memory fades toward a blank, at every decay and every noise.** Left
without rehearsal, the chance that any cue brings back any item tends to 0.
Postulate: ACT-R's declarative memory, with decay > 0, temperature > 0, a
blank weight θ > 0 and a mismatch factor μ ≥ 0. Condition: no use lies in the
future. At decay = temperature = 1 this is CogLib's memory, where Cockpit's
`recall_fades` says the same. -/
theorem recall_fades_at_every_decay
    (parameters : act_r_parameters)
    (h_decay_is_positive : 0 < parameters.decay)
    (h_temperature_is_positive : 0 < parameters.temperature)
    (h_blank_weight_is_positive : 0 < parameters.blank_weight)
    (h_mismatch_factor_is_not_negative : 0 ≤ parameters.mismatch_factor)
    (memory : ActState)
    (h_nothing_is_in_the_future : nothing_is_in_the_future memory)
    (cue : Item)
    (item : Item)
    : Tendsto
        (fun delay : ℕ =>
          chance_of_recalling parameters (wait_without_rehearsal delay memory) cue item)
        atTop (𝓝 0)
  := by
    have each_chunk_fades :=
      fun chunk (h_it_is_one_of_the_item's_chunks :
          chunk ∈ memory.chunks.filter (fun chunk => chunk.code == item)) =>
        chunk_weight_fades parameters h_decay_is_positive h_temperature_is_positive
          memory.now cue chunk
          (h_nothing_is_in_the_future chunk (List.mem_of_mem_filter h_it_is_one_of_the_item's_chunks))
    have the_item's_weight_fades :
        Tendsto
          (fun delay : ℕ => weight_of_item parameters (wait_without_rehearsal delay memory) cue item)
          atTop (𝓝 0)
      := by
        simpa [weight_of_item, wait_without_rehearsal] using
          tendsto_list_sum (memory.chunks.filter (fun chunk => chunk.code == item))
            each_chunk_fades
    have the_bound_fades :=
      the_item's_weight_fades.div_const parameters.blank_weight
    rw [zero_div] at the_bound_fades
    apply squeeze_zero _ _ the_bound_fades
    · intro delay
      exact div_nonneg
        (weight_of_item_is_not_negative parameters h_mismatch_factor_is_not_negative _ cue item)
        (h_blank_weight_is_positive.le.trans
          (the_blank_is_part_of_the_total parameters h_mismatch_factor_is_not_negative _ cue))
    · intro delay
      exact div_le_div_of_nonneg_left
        (weight_of_item_is_not_negative parameters h_mismatch_factor_is_not_negative _ cue item)
        h_blank_weight_is_positive
        (the_blank_is_part_of_the_total parameters h_mismatch_factor_is_not_negative _ cue)

/-! ### Seeing an item again -/

/-- A use one step ago adds exactly 1 to the base level, whatever the decay: its age is 1, and `1` to any power is `1`. -/
theorem uses_one_step_ago_add_one_each
    (decay : ℝ)
    (now : ℕ)
    (h_the_clock_has_started : 1 ≤ now)
    (times_seen : ℕ)
    (uses : List ℕ)
    : (base_level decay now ((List.replicate times_seen (now - 1)) ++ uses))
        = (times_seen : ℝ) + (base_level decay now uses)
  := by
    have the_age_is_one : now - (now - 1) = 1 := by omega
    simp only [base_level, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, the_age_is_one, Nat.cast_one, Real.one_rpow, nsmul_eq_mul, mul_one]

/-- A sum over chunks is the part for one item plus the part for the rest. -/
theorem the_item's_part_and_the_rest
    (chunks : List Chunk)
    (weight : Chunk → ℝ)
    (item : Item)
    : ((chunks.map weight).sum)
        = ((chunks.filter (fun chunk => chunk.code == item)).map weight).sum
          + ((chunks.filter (fun chunk => !(chunk.code == item))).map weight).sum
  := by
    induction chunks with
    | nil => simp
    | cons chunk chunks the_rest_splits =>
      by_cases h_it_is_the_item : chunk.code == item
      · simp only [List.map_cons, List.sum_cons, List.filter_cons, h_it_is_the_item,
          ite_true, Bool.not_true, Bool.false_eq_true, ite_false, the_rest_splits]
        -- bookkeeping: regroup a sum of three terms
        ring
      · simp only [List.map_cons, List.sum_cons, List.filter_cons, h_it_is_the_item,
          Bool.false_eq_true, ite_false, Bool.not_false, ite_true, the_rest_splits]
        -- bookkeeping: regroup a sum of three terms
        ring

/-- What seeing `item` does to one chunk: `times_seen` uses one step ago, if it holds the item. -/
def seen_again
    (now : ℕ)
    (item : Item)
    (times_seen : ℕ)
    (chunk : Chunk)
    : Chunk
  :=
    if chunk.code = item
      then ⟨chunk.code, (List.replicate times_seen (now - 1)) ++ chunk.uses⟩
      else chunk

theorem seeing_is_seen_again
    (memory : ActState)
    (item : Item)
    (times_seen : ℕ)
    : (rehearse memory item times_seen)
        = ⟨memory.now, memory.chunks.map (seen_again memory.now item times_seen)⟩
  := by
    rfl

theorem seen_again_keeps_the_item
    (now : ℕ)
    (item : Item)
    (times_seen : ℕ)
    (chunk : Chunk)
    : (seen_again now item times_seen chunk).code = chunk.code
  := by
    unfold seen_again
    split <;> rfl

/-- Picking out the chunks of some item before or after seeing comes to the same thing. -/
theorem picking_commutes_with_seeing
    (chunks : List Chunk)
    (now : ℕ)
    (item : Item)
    (times_seen : ℕ)
    (pick : Item → Bool)
    : ((chunks.map (seen_again now item times_seen)).filter (fun chunk => pick chunk.code))
        = ((chunks.filter (fun chunk => pick chunk.code)).map (seen_again now item times_seen))
  := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro chunk _
    simp only [Function.comp_apply, seen_again_keeps_the_item]

/-- Seeing one item leaves the chunks of every other item as they were. -/
theorem seeing_leaves_the_others_alone
    (chunks : List Chunk)
    (now : ℕ)
    (item : Item)
    (times_seen : ℕ)
    (pick : Item → Bool)
    (h_the_item_is_not_picked : (pick item) = false)
    : ((chunks.filter (fun chunk => pick chunk.code)).map (seen_again now item times_seen))
        = (chunks.filter (fun chunk => pick chunk.code))
  := by
    conv => rhs; rw [← List.map_id (chunks.filter (fun chunk => pick chunk.code))]
    apply List.map_congr_left
    intro chunk h_it_is_picked
    have it_is_not_the_item : chunk.code ≠ item := by
      intro h_it_is_the_item
      have it_is_picked := (List.mem_filter.mp h_it_is_picked).2
      rw [h_it_is_the_item, h_the_item_is_not_picked] at it_is_picked
      exact Bool.false_ne_true it_is_picked
    simp only [seen_again, it_is_not_the_item, ite_false, id]

/-- Seeing an item never lowers the weight of one of its chunks, and raises it if the cue
doesn't rule the item out. -/
theorem seeing_raises_a_chunk's_weight
    (parameters : act_r_parameters)
    (h_temperature_is_positive : 0 < parameters.temperature)
    (h_mismatch_factor_is_not_negative : 0 ≤ parameters.mismatch_factor)
    (now : ℕ)
    (h_the_clock_has_started : 1 ≤ now)
    (cue : Item)
    (item : Item)
    (times_seen : ℕ)
    (h_seen_at_least_once : 1 ≤ times_seen)
    (chunk : Chunk)
    (h_it_holds_the_item : chunk.code = item)
    : (chunk_weight parameters now cue chunk)
        ≤ (chunk_weight parameters now cue (seen_again now item times_seen chunk))
      ∧ ((0 < (parameters.mismatch_factor ^ (mismatches parameters.features cue item)))
          → ((chunk_weight parameters now cue chunk)
              < (chunk_weight parameters now cue (seen_again now item times_seen chunk))))
  := by
    have one_over_temperature_is_positive : 0 < (1 / parameters.temperature) :=
      one_div_pos.mpr h_temperature_is_positive
    have the_base_level_before := base_level_is_not_negative parameters.decay now chunk.uses
    have the_base_level_after :
        (base_level parameters.decay now (seen_again now item times_seen chunk).uses)
          = (times_seen : ℝ) + (base_level parameters.decay now chunk.uses)
      := by
        simp only [seen_again, h_it_holds_the_item, ite_true]
        exact uses_one_step_ago_add_one_each parameters.decay now h_the_clock_has_started
          times_seen chunk.uses
    have it_was_seen : (1 : ℝ) ≤ (times_seen : ℝ) := by exact_mod_cast h_seen_at_least_once
    have the_base_level_rises :
        (base_level parameters.decay now chunk.uses)
          < (base_level parameters.decay now (seen_again now item times_seen chunk).uses)
      := by
        rw [the_base_level_after]
        -- bookkeeping: b < n + b when n ≥ 1
        linarith
    have the_power_rises :=
      Real.rpow_lt_rpow the_base_level_before the_base_level_rises one_over_temperature_is_positive
    have the_code_is_kept := seen_again_keeps_the_item now item times_seen chunk
    unfold chunk_weight
    rw [the_code_is_kept, h_it_holds_the_item]
    have the_mismatch_part_is_not_negative :=
      pow_nonneg h_mismatch_factor_is_not_negative (mismatches parameters.features cue item)
    constructor
    · exact mul_le_mul_of_nonneg_right the_power_rises.le the_mismatch_part_is_not_negative
    · intro h_the_cue_does_not_rule_it_out
      exact mul_lt_mul_of_pos_right the_power_rises h_the_cue_does_not_rule_it_out

/-- The item's weight, and everyone else's, after seeing it. -/
theorem the_weights_after_seeing
    (parameters : act_r_parameters)
    (memory : ActState)
    (cue : Item)
    (item : Item)
    (times_seen : ℕ)
    : ((weight_of_item parameters (rehearse memory item times_seen) cue item)
        = ((memory.chunks.filter (fun chunk => chunk.code == item)).map
            (fun chunk => chunk_weight parameters memory.now cue
              (seen_again memory.now item times_seen chunk))).sum)
      ∧ ((total_weight parameters (rehearse memory item times_seen) cue)
          = parameters.blank_weight
            + (weight_of_item parameters (rehearse memory item times_seen) cue item)
            + ((memory.chunks.filter (fun chunk => !(chunk.code == item))).map
                (chunk_weight parameters memory.now cue)).sum)
  := by
    have the_item's_chunks :=
      picking_commutes_with_seeing memory.chunks memory.now item times_seen
        (fun code => code == item)
    have the_other_chunks :=
      picking_commutes_with_seeing memory.chunks memory.now item times_seen
        (fun code => !(code == item))
    have the_others_are_untouched :=
      seeing_leaves_the_others_alone memory.chunks memory.now item times_seen
        (fun code => !(code == item)) (by simp)
    constructor
    · simp only [weight_of_item, seeing_is_seen_again, the_item's_chunks, List.map_map]
      rfl
    · simp only [total_weight, weight_of_item, seeing_is_seen_again]
      rw [the_item's_part_and_the_rest _ _ item, the_other_chunks, the_others_are_untouched]
      -- bookkeeping: regroup a sum of three terms
      ring

/-- Before seeing: the total is the blank, the item, and the rest. -/
theorem the_weights_before_seeing
    (parameters : act_r_parameters)
    (memory : ActState)
    (cue : Item)
    (item : Item)
    : (total_weight parameters memory cue)
        = parameters.blank_weight
          + (weight_of_item parameters memory cue item)
          + ((memory.chunks.filter (fun chunk => !(chunk.code == item))).map
              (chunk_weight parameters memory.now cue)).sum
  := by
    unfold total_weight weight_of_item
    rw [the_item's_part_and_the_rest _ _ item]
    -- bookkeeping: regroup a sum of three terms
    ring

/-- Seeing an item raises its weight, if the cue doesn't rule it out. -/
theorem seeing_raises_the_item's_weight
    (parameters : act_r_parameters)
    (h_temperature_is_positive : 0 < parameters.temperature)
    (h_mismatch_factor_is_not_negative : 0 ≤ parameters.mismatch_factor)
    (memory : ActState)
    (h_the_clock_has_started : 1 ≤ memory.now)
    (cue : Item)
    (item : Item)
    (h_the_item_is_in_memory : ∃ chunk ∈ memory.chunks, chunk.code = item)
    (h_the_cue_does_not_rule_it_out :
      0 < (parameters.mismatch_factor ^ (mismatches parameters.features cue item)))
    (times_seen : ℕ)
    (h_seen_at_least_once : 1 ≤ times_seen)
    : (weight_of_item parameters memory cue item)
        < (weight_of_item parameters (rehearse memory item times_seen) cue item)
  := by
    rw [(the_weights_after_seeing parameters memory cue item times_seen).1]
    obtain ⟨chunk, h_it_is_in_memory, h_it_holds_the_item⟩ := h_the_item_is_in_memory
    have it_is_one_of_the_item's_chunks :
        chunk ∈ memory.chunks.filter (fun chunk => chunk.code == item)
      :=
        List.mem_filter.mpr ⟨h_it_is_in_memory, beq_iff_eq.mpr h_it_holds_the_item⟩
    have each_chunk_of_the_item_rises_or_stays :
        ∀ chunk' ∈ memory.chunks.filter (fun chunk => chunk.code == item),
          (chunk_weight parameters memory.now cue chunk')
            ≤ (chunk_weight parameters memory.now cue
                (seen_again memory.now item times_seen chunk'))
      := by
        intro chunk' h_it_is_one_of_them
        exact (seeing_raises_a_chunk's_weight parameters h_temperature_is_positive
          h_mismatch_factor_is_not_negative memory.now h_the_clock_has_started cue item
          times_seen h_seen_at_least_once chunk'
          (beq_iff_eq.mp (List.mem_filter.mp h_it_is_one_of_them).2)).1
    have this_chunk_rises :=
      (seeing_raises_a_chunk's_weight parameters h_temperature_is_positive
        h_mismatch_factor_is_not_negative memory.now h_the_clock_has_started cue item
        times_seen h_seen_at_least_once chunk h_it_holds_the_item).2
        h_the_cue_does_not_rule_it_out
    exact List.sum_lt_sum
      (chunk_weight parameters memory.now cue)
      (fun chunk' => chunk_weight parameters memory.now cue
        (seen_again memory.now item times_seen chunk'))
      each_chunk_of_the_item_rises_or_stays
      ⟨chunk, it_is_one_of_the_item's_chunks, this_chunk_rises⟩

/-- **Seeing an item makes it more likely to be recalled, at every decay and every noise.**
Seeing (or hearing) `item` `times_seen` times, one step ago, raises the chance that the cue
brings it back. Postulate: ACT-R's declarative memory, with temperature > 0, a blank
weight θ > 0 and a mismatch factor μ ≥ 0. Conditions: the clock has started, the item is
in memory, and the cue doesn't rule it out (μ^m > 0). No condition on the decay: a use of
age 1 adds 1 to the base level whatever the decay is. -/
theorem seeing_raises_recall
    (parameters : act_r_parameters)
    (h_temperature_is_positive : 0 < parameters.temperature)
    (h_blank_weight_is_positive : 0 < parameters.blank_weight)
    (h_mismatch_factor_is_not_negative : 0 ≤ parameters.mismatch_factor)
    (memory : ActState)
    (h_the_clock_has_started : 1 ≤ memory.now)
    (cue : Item)
    (item : Item)
    (h_the_item_is_in_memory : ∃ chunk ∈ memory.chunks, chunk.code = item)
    (h_the_cue_does_not_rule_it_out :
      0 < (parameters.mismatch_factor ^ (mismatches parameters.features cue item)))
    (times_seen : ℕ)
    (h_seen_at_least_once : 1 ≤ times_seen)
    : (chance_of_recalling parameters memory cue item)
        < (chance_of_recalling parameters (rehearse memory item times_seen) cue item)
  := by
    obtain ⟨the_weights_after, the_total_after⟩ :=
      the_weights_after_seeing parameters memory cue item times_seen
    have the_total_before := the_weights_before_seeing parameters memory cue item
    set the_rest :=
      ((memory.chunks.filter (fun chunk => !(chunk.code == item))).map
        (chunk_weight parameters memory.now cue)).sum
    have the_rest_is_not_negative : 0 ≤ the_rest := by
      apply List.sum_nonneg
      intro term h_term_is_in_the_sum
      obtain ⟨chunk, _, h_term_is_this_chunk⟩ := List.mem_map.mp h_term_is_in_the_sum
      rw [← h_term_is_this_chunk]
      exact chunk_weight_is_not_negative parameters h_mismatch_factor_is_not_negative
        memory.now cue chunk
    set before := weight_of_item parameters memory cue item
    set after := weight_of_item parameters (rehearse memory item times_seen) cue item
    have before_is_not_negative : 0 ≤ before :=
      weight_of_item_is_not_negative parameters h_mismatch_factor_is_not_negative memory cue item
    have the_item's_weight_rises : before < after :=
      seeing_raises_the_item's_weight parameters h_temperature_is_positive
        h_mismatch_factor_is_not_negative memory h_the_clock_has_started cue item
        h_the_item_is_in_memory h_the_cue_does_not_rule_it_out times_seen
        h_seen_at_least_once
    unfold chance_of_recalling
    rw [the_total_after, the_total_before]
    -- a share w / (θ + w + r) grows with w when θ + r > 0
    have the_others_are_positive : 0 < (parameters.blank_weight + the_rest) := by linarith
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- **Seeing an item makes every other item less likely to be recalled, at every decay and
every noise.** The same use that raises the item it rehearses lowers each of its rivals:
the rival's weight is unchanged, and the total has grown. Postulate and conditions as in
`seeing_raises_recall`, and the rival is a different item with some weight to lose. -/
theorem seeing_lowers_rivals
    (parameters : act_r_parameters)
    (h_temperature_is_positive : 0 < parameters.temperature)
    (h_blank_weight_is_positive : 0 < parameters.blank_weight)
    (h_mismatch_factor_is_not_negative : 0 ≤ parameters.mismatch_factor)
    (memory : ActState)
    (h_the_clock_has_started : 1 ≤ memory.now)
    (cue : Item)
    (item : Item)
    (h_the_item_is_in_memory : ∃ chunk ∈ memory.chunks, chunk.code = item)
    (h_the_cue_does_not_rule_it_out :
      0 < (parameters.mismatch_factor ^ (mismatches parameters.features cue item)))
    (times_seen : ℕ)
    (h_seen_at_least_once : 1 ≤ times_seen)
    (rival : Item)
    (h_the_rival_is_another_item : rival ≠ item)
    (h_the_rival_has_a_chance : 0 < (chance_of_recalling parameters memory cue rival))
    : (chance_of_recalling parameters (rehearse memory item times_seen) cue rival)
        < (chance_of_recalling parameters memory cue rival)
  := by
    have the_rival's_weight_is_unchanged :
        (weight_of_item parameters (rehearse memory item times_seen) cue rival)
          = (weight_of_item parameters memory cue rival)
      := by
        have the_rival's_chunks :=
          picking_commutes_with_seeing memory.chunks memory.now item times_seen
            (fun code => code == rival)
        have they_are_untouched :=
          seeing_leaves_the_others_alone memory.chunks memory.now item times_seen
            (fun code => code == rival)
            (by simpa using h_the_rival_is_another_item.symm)
        simp only [weight_of_item, seeing_is_seen_again, the_rival's_chunks,
          they_are_untouched]
    have the_total_grows :
        (total_weight parameters memory cue)
          < (total_weight parameters (rehearse memory item times_seen) cue)
      := by
        obtain ⟨the_weights_after, the_total_after⟩ :=
          the_weights_after_seeing parameters memory cue item times_seen
        have the_total_before := the_weights_before_seeing parameters memory cue item
        have the_item's_weight_rises :=
          seeing_raises_the_item's_weight parameters h_temperature_is_positive
            h_mismatch_factor_is_not_negative memory h_the_clock_has_started cue item
            h_the_item_is_in_memory h_the_cue_does_not_rule_it_out times_seen
            h_seen_at_least_once
        rw [the_total_after, the_total_before]
        -- bookkeeping: θ + w + r < θ + w' + r when w < w'
        linarith
    have the_total_before_is_positive : 0 < (total_weight parameters memory cue) :=
      h_blank_weight_is_positive.trans_le
        (the_blank_is_part_of_the_total parameters h_mismatch_factor_is_not_negative memory cue)
    have the_rival's_weight_is_positive : 0 < (weight_of_item parameters memory cue rival) := by
      unfold chance_of_recalling at h_the_rival_has_a_chance
      exact (div_pos_iff_of_pos_right the_total_before_is_positive).mp h_the_rival_has_a_chance
    unfold chance_of_recalling
    rw [the_rival's_weight_is_unchanged]
    exact div_lt_div_of_pos_left the_rival's_weight_is_positive the_total_before_is_positive
      the_total_grows

end cog.cockpit_real
