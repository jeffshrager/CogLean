/-
Experience, with ACT-R's full parameters.

Cockpit's `Experience.lean` proves, at decay = temperature = 1, that each
flight makes today's speed harder to recall without limit (`1 / (θ + H n)`),
and a bug's meaning easier (`H n / (θ + H n)`). Here the decay δ and the
temperature t are free. The two closed forms become

  today's number:   1 / (θ + Σ_{i ≤ n} i^(-δ/t))
  a bug's meaning:  B^(1/t) / (θ + B^(1/t)),   B = Σ_{i ≤ n} i^(-δ)

and whether each goes all the way depends on a p-series: Σ i^(-p) grows
without bound if p ≤ 1 and converges if p > 1. So there are four regimes:

* `number_recall_vanishes` (δ/t ≤ 1): recall of today's number goes to 0.
* `number_recall_levels_off` (δ/t > 1): it levels off at 1 / (θ + Σ' i^(-δ/t)) > 0.
* `meaning_recall_becomes_certain` (δ ≤ 1): recall of a bug's meaning goes to 1.
* `meaning_recall_levels_off` (δ > 1): it levels off below 1.

The prototype `Cockpit/analysis/cockpit_real_check.py` checks both closed forms and
tabulates the regimes. At δ = t = 1 both sums are harmonic numbers; see
`bridges.lean`.
-/

import cockpit_real.activation_real
import ACTR.PowerLaw
import Cockpit.Experience

set_option autoImplicit false

namespace cog.cockpit_real

open Cog Cog.Act Cog.Cockpit Cog.ACTR Filter Topology

/-! ### The memory a run of flights leaves -/

/-- With a different number on every flight, flight `i` leaves one chunk, used once, at time `i`. -/
theorem one_chunk_per_flight
    (today's_number : ℕ → Item)
    (h_a_different_number_every_flight :
      ∀ i j, ((today's_number i) = (today's_number j)) → (i = j))
    (n : ℕ)
    : (flights today's_number n).chunks
        = (List.range n).map (fun i => (⟨today's_number i, [i]⟩ : Chunk))
  := by
    induction n with
    | zero => rfl
    | succ n the_first_n_flights =>
      obtain ⟨_, the_clock_reads_n, every_chunk_is_an_earlier_flight⟩ :=
        flights_codes today's_number h_a_different_number_every_flight n
      have today's_number_is_new :
          (today's_number n) ∉ (flights today's_number n).chunks.map Chunk.code
        := by
          intro h_it_was_there
          obtain ⟨chunk, h_chunk_is_there, h_chunk_holds_it⟩ := List.mem_map.mp h_it_was_there
          obtain ⟨i, h_i_is_earlier, h_chunk_is_flight_i⟩ :=
            every_chunk_is_an_earlier_flight chunk h_chunk_is_there
          have i_is_n :=
            h_a_different_number_every_flight i n
              (h_chunk_is_flight_i.symm.trans h_chunk_holds_it)
          exact Nat.lt_irrefl n (i_is_n ▸ h_i_is_earlier)
      simp only [flights, study_fresh (flights today's_number n) (today's_number n)
        today's_number_is_new, the_first_n_flights, the_clock_reads_n, List.range_succ,
        List.map_append, List.map_cons, List.map_nil]

/-- A list sum over `0, …, n-1` is the `Finset` sum over `range n`. -/
theorem list_sum_is_finset_sum
    (term : ℕ → ℝ)
    (n : ℕ)
    : (((List.range n).map term).sum) = (∑ i ∈ Finset.range n, (term i))
  := by
    induction n with
    | zero => rfl
    | succ n the_first_n_terms =>
      rw [List.range_succ, List.map_append, List.sum_append, the_first_n_terms,
        Finset.sum_range_succ]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- Summing over the ages of uses at `0, …, now-1` is summing over `1, …, now`. -/
theorem summing_by_age
    (p : ℝ)
    (now : ℕ)
    : (((List.range now).map (fun used_at => ((now - used_at : ℕ) : ℝ) ^ (-p))).sum)
        = (baseSpaced p now)
  := by
    rw [list_sum_is_finset_sum]
    unfold baseSpaced
    calc (∑ used_at ∈ Finset.range now, ((now - used_at : ℕ) : ℝ) ^ (-p))
        = (∑ j ∈ Finset.range now, (((now - 1 - j) + 1 : ℕ) : ℝ) ^ (-p))
          := by
            apply Finset.sum_congr rfl
            intro j h_j_is_in_range
            have j_is_before_now : j < now := Finset.mem_range.mp h_j_is_in_range
            have the_age_is_the_same : now - j = (now - 1 - j) + 1 := by omega
            rw [the_age_is_the_same]
      _ = (∑ k ∈ Finset.range now, ((k + 1 : ℕ) : ℝ) ^ (-p))
          := Finset.sum_range_reflect (fun k => ((k + 1 : ℕ) : ℝ) ^ (-p)) now

/-- One use of age `a` has weight `a^(-δ/t)` under a cue that matches it. -/
theorem weight_of_one_use
    (parameters : act_r_parameters)
    (now : ℕ)
    (cue : Item)
    (chunk : Chunk)
    (used_at : ℕ)
    (h_used_once : chunk.uses = [used_at])
    (h_the_cue_matches_it : (mismatches parameters.features cue chunk.code) = 0)
    : (chunk_weight parameters now cue chunk)
        = ((now - used_at : ℕ) : ℝ) ^ (-(parameters.decay / parameters.temperature))
  := by
    have the_exponents_combine :
        (-(parameters.decay / parameters.temperature))
          = ((-parameters.decay) * (1 / parameters.temperature))
      := by ring
    simp only [chunk_weight, base_level, h_used_once, h_the_cue_matches_it, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero, mul_one]
    rw [the_exponents_combine, Real.rpow_mul (Nat.cast_nonneg (now - used_at))]

/-! ### The two closed forms -/

/-- **Recalling today's number on flight `n+1`: `1 / (θ + Σ_{i ≤ n+1} i^(-δ/t))`.**
Postulate: ACT-R's declarative memory. Conditions: a different number on every
flight, and a cue that matches them all equally (it carries no information about
which flight is today's). At δ = t = 1 this is Cockpit's `number_recall`. -/
theorem number_recall_at_every_decay
    (parameters : act_r_parameters)
    (today's_number : ℕ → Item)
    (h_a_different_number_every_flight :
      ∀ i j, ((today's_number i) = (today's_number j)) → (i = j))
    (cue : Item)
    (h_the_cue_matches_every_number :
      ∀ i, (mismatches parameters.features cue (today's_number i)) = 0)
    (n : ℕ)
    : (chance_of_recalling parameters (flights today's_number (n + 1)) cue (today's_number n))
        = 1 / (parameters.blank_weight
                + (baseSpaced (parameters.decay / parameters.temperature) (n + 1)))
  := by
    have the_clock_reads_n_plus_one :=
      (flights_codes today's_number h_a_different_number_every_flight (n + 1)).2.1
    have the_chunks :=
      one_chunk_per_flight today's_number h_a_different_number_every_flight (n + 1)
    have each_flight's_weight :
        ∀ i, (chunk_weight parameters (n + 1) cue ⟨today's_number i, [i]⟩)
          = ((n + 1 - i : ℕ) : ℝ) ^ (-(parameters.decay / parameters.temperature))
      :=
        fun i => weight_of_one_use parameters (n + 1) cue ⟨today's_number i, [i]⟩ i rfl
          (h_the_cue_matches_every_number i)
    have only_today's_chunk_holds_today's_number :
        ((List.range (n + 1)).map (fun i => (⟨today's_number i, [i]⟩ : Chunk))).filter
            (fun chunk => chunk.code == (today's_number n))
          = [⟨today's_number n, [n]⟩]
      := by
        rw [List.range_succ, List.map_append, List.filter_append]
        have no_earlier_chunk_holds_it :
            ((List.range n).map (fun i => (⟨today's_number i, [i]⟩ : Chunk))).filter
                (fun chunk => chunk.code == (today's_number n))
              = []
          := by
            rw [List.filter_eq_nil_iff]
            intro chunk h_chunk_is_earlier h_it_holds_today's_number
            obtain ⟨i, h_i_is_in_range, h_chunk_is_flight_i⟩ := List.mem_map.mp h_chunk_is_earlier
            rw [← h_chunk_is_flight_i] at h_it_holds_today's_number
            have i_is_n :=
              h_a_different_number_every_flight i n (beq_iff_eq.mp h_it_holds_today's_number)
            have i_is_before_n := List.mem_range.mp h_i_is_in_range
            rw [i_is_n] at i_is_before_n
            exact Nat.lt_irrefl n i_is_before_n
        rw [no_earlier_chunk_holds_it]
        simp only [List.map_cons, List.map_nil, List.filter_cons, beq_self_eq_true, ite_true,
          List.filter_nil, List.nil_append]
    have the_age_of_today's_use : n + 1 - n = 1 := by omega
    unfold chance_of_recalling weight_of_item total_weight
    rw [the_clock_reads_n_plus_one, the_chunks, only_today's_chunk_holds_today's_number,
      List.map_map]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Function.comp_def, each_flight's_weight, the_age_of_today's_use, Nat.cast_one,
      Real.one_rpow]
    rw [summing_by_age]

/-- **Recalling a bug's meaning on flight `n+1`: `B^(1/t) / (θ + B^(1/t))`, with
`B = Σ_{i ≤ n+1} i^(-δ)`.** Postulate: ACT-R's declarative memory. Condition: the
meaning is the same on every flight, and the cue matches it. At δ = t = 1 this is
Cockpit's `meaning_recall`. -/
theorem meaning_recall_at_every_decay
    (parameters : act_r_parameters)
    (meaning : Item)
    (cue : Item)
    (h_the_cue_matches_the_meaning : (mismatches parameters.features cue meaning) = 0)
    (n : ℕ)
    : (chance_of_recalling parameters (flights (fun _ => meaning) (n + 1)) cue meaning)
        = ((baseSpaced parameters.decay (n + 1)) ^ (1 / parameters.temperature))
          / (parameters.blank_weight
              + ((baseSpaced parameters.decay (n + 1)) ^ (1 / parameters.temperature)))
  := by
    have the_base_level :
        (base_level parameters.decay (n + 1) (List.range (n + 1)).reverse)
          = (baseSpaced parameters.decay (n + 1))
      := by
        unfold base_level
        rw [List.map_reverse, List.sum_reverse, summing_by_age]
    unfold chance_of_recalling weight_of_item total_weight
    rw [flights_same meaning n]
    simp only [List.filter_cons, beq_self_eq_true, ite_true, List.filter_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, chunk_weight,
      h_the_cue_matches_the_meaning, pow_zero, mul_one, the_base_level]

/-! ### Where experience leads: the four regimes -/

/-- `Σ_{i ≤ n} i^(-p)` grows without bound if `p ≤ 1`. -/
theorem the_sum_grows_without_bound
    (p : ℝ)
    (h_p_is_at_most_one : p ≤ 1)
    : Tendsto (fun n => baseSpaced p n) atTop atTop
  := by
    have the_terms_are_not_negative : ∀ k : ℕ, 0 ≤ (((k + 1 : ℕ) : ℝ) ^ (-p)) :=
      fun k => Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) (-p)
    have the_series_diverges : ¬ Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-p)) := by
      intro h_it_converges
      have the_unshifted_series_converges :
          Summable (fun k : ℕ => (k : ℝ) ^ (-p))
        :=
          (summable_nat_add_iff 1).mp h_it_converges
      have minus_p_is_below_minus_one := Real.summable_nat_rpow.mp the_unshifted_series_converges
      -- bookkeeping: -p < -1 contradicts p ≤ 1
      linarith
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg the_terms_are_not_negative).mp
      the_series_diverges

/-- `Σ_{i ≤ n} i^(-p)` converges if `p > 1`. -/
theorem the_sum_converges
    (p : ℝ)
    (h_p_is_above_one : 1 < p)
    : Tendsto (fun n => baseSpaced p n) atTop
        (𝓝 (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-p)))
  := by
    have the_unshifted_series_converges : Summable (fun k : ℕ => (k : ℝ) ^ (-p)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have the_series_converges : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-p)) :=
      (summable_nat_add_iff 1).mpr the_unshifted_series_converges
    exact the_series_converges.hasSum.tendsto_sum_nat

/-- **Experience erases today's number when δ/t ≤ 1.** Recall of today's number on
flight `n+1` tends to 0, whatever the blank's weight. Postulate and conditions as in
`number_recall_at_every_decay`. At δ = t = 1 (δ/t = 1, the harmonic series) this is
Cockpit's result; with ACT-R's δ = 0.5 it needs noise `s ≥ 0.5/√2 ≈ 0.354`. -/
theorem number_recall_vanishes
    (parameters : act_r_parameters)
    (h_decay_over_temperature_is_at_most_one :
      (parameters.decay / parameters.temperature) ≤ 1)
    (today's_number : ℕ → Item)
    (h_a_different_number_every_flight :
      ∀ i j, ((today's_number i) = (today's_number j)) → (i = j))
    (cue : Item)
    (h_the_cue_matches_every_number :
      ∀ i, (mismatches parameters.features cue (today's_number i)) = 0)
    : Tendsto
        (fun n : ℕ =>
          chance_of_recalling parameters (flights today's_number (n + 1)) cue (today's_number n))
        atTop (𝓝 0)
  := by
    have the_sum_grows :=
      (the_sum_grows_without_bound (parameters.decay / parameters.temperature)
        h_decay_over_temperature_is_at_most_one).comp (tendsto_add_atTop_nat 1)
    have the_total_grows := tendsto_atTop_add_const_left atTop parameters.blank_weight the_sum_grows
    have one_over_the_total_vanishes := the_total_grows.inv_tendsto_atTop
    simp only [number_recall_at_every_decay parameters today's_number
      h_a_different_number_every_flight cue h_the_cue_matches_every_number, one_div]
    exact one_over_the_total_vanishes

/-- **When δ/t > 1, experience never erases today's number.** Recall of today's number
levels off at `1 / (θ + Σ'_{i ≥ 1} i^(-δ/t))`, which is positive. Recent flights dominate
the memory, and the long tail of old ones adds only a bounded amount of interference.
Postulate and conditions as in `number_recall_at_every_decay`, with θ ≥ 0. With ACT-R's
δ = 0.5 this is the case for noise `s < 0.354`; at s = 0.25 the limit is about 0.25. -/
theorem number_recall_levels_off
    (parameters : act_r_parameters)
    (h_blank_weight_is_not_negative : 0 ≤ parameters.blank_weight)
    (h_decay_over_temperature_is_above_one : 1 < (parameters.decay / parameters.temperature))
    (today's_number : ℕ → Item)
    (h_a_different_number_every_flight :
      ∀ i j, ((today's_number i) = (today's_number j)) → (i = j))
    (cue : Item)
    (h_the_cue_matches_every_number :
      ∀ i, (mismatches parameters.features cue (today's_number i)) = 0)
    : Tendsto
        (fun n : ℕ =>
          chance_of_recalling parameters (flights today's_number (n + 1)) cue (today's_number n))
        atTop
        (𝓝 (1 / (parameters.blank_weight
          + (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(parameters.decay / parameters.temperature))))))
      ∧ (0 < (1 / (parameters.blank_weight
          + (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(parameters.decay / parameters.temperature))))))
  := by
    set p := parameters.decay / parameters.temperature
    have the_tail_is_at_least_the_first_term :
        1 ≤ (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-p))
      := by
        have the_series_converges : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-p)) :=
          (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
        have the_first_term_is_one : (((0 + 1 : ℕ) : ℝ) ^ (-p)) = 1 := by
          simp only [zero_add, Nat.cast_one, Real.one_rpow]
        rw [← the_first_term_is_one]
        exact the_series_converges.le_tsum 0
          (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) (-p))
    have the_limit_total_is_positive :
        0 < (parameters.blank_weight + (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-p)))
      := by linarith
    have the_sum_converges' :=
      (the_sum_converges p h_decay_over_temperature_is_above_one).comp (tendsto_add_atTop_nat 1)
    have the_share_converges :=
      (tendsto_const_nhds (x := (1 : ℝ))).div
        (the_sum_converges'.const_add parameters.blank_weight)
        the_limit_total_is_positive.ne'
    constructor
    · simp only [number_recall_at_every_decay parameters today's_number
        h_a_different_number_every_flight cue h_the_cue_matches_every_number]
      exact the_share_converges
    · exact one_div_pos.mpr the_limit_total_is_positive

/-- `x / (θ + x)` tends to 1 as `x` grows without bound. -/
theorem a_growing_share_tends_to_one
    (blank_weight : ℝ)
    (weight : ℕ → ℝ)
    (h_the_weight_grows : Tendsto weight atTop atTop)
    : Tendsto (fun n => (weight n) / (blank_weight + (weight n))) atTop (𝓝 1)
  := by
    have the_total_grows := tendsto_atTop_add_const_left atTop blank_weight h_the_weight_grows
    have the_blank's_share_vanishes :
        Tendsto (fun n => blank_weight * (blank_weight + (weight n))⁻¹) atTop (𝓝 0)
      := by
        have := (the_total_grows.inv_tendsto_atTop).const_mul blank_weight
        rwa [mul_zero] at this
    have the_rest_tends_to_one := (tendsto_const_nhds (x := (1 : ℝ))).sub the_blank's_share_vanishes
    rw [sub_zero] at the_rest_tends_to_one
    apply the_rest_tends_to_one.congr'
    filter_upwards [the_total_grows.eventually_gt_atTop 0] with n h_the_total_is_positive
    -- bookkeeping: 1 - θ/(θ + x) = x/(θ + x) when θ + x > 0
    field_simp
    ring

/-- **Experience makes a bug's meaning certain when δ ≤ 1.** Recall of the meaning on
flight `n+1` tends to 1, at every temperature. Postulate and condition as in
`meaning_recall_at_every_decay`, with temperature > 0. -/
theorem meaning_recall_becomes_certain
    (parameters : act_r_parameters)
    (h_temperature_is_positive : 0 < parameters.temperature)
    (h_decay_is_at_most_one : parameters.decay ≤ 1)
    (meaning : Item)
    (cue : Item)
    (h_the_cue_matches_the_meaning : (mismatches parameters.features cue meaning) = 0)
    : Tendsto
        (fun n : ℕ =>
          chance_of_recalling parameters (flights (fun _ => meaning) (n + 1)) cue meaning)
        atTop (𝓝 1)
  := by
    have the_base_level_grows :=
      (the_sum_grows_without_bound parameters.decay h_decay_is_at_most_one).comp
        (tendsto_add_atTop_nat 1)
    have the_weight_grows :=
      (tendsto_rpow_atTop (one_div_pos.mpr h_temperature_is_positive)).comp
        the_base_level_grows
    simp only [meaning_recall_at_every_decay parameters meaning cue
      h_the_cue_matches_the_meaning]
    exact a_growing_share_tends_to_one parameters.blank_weight
      (fun n => (baseSpaced parameters.decay (n + 1)) ^ (1 / parameters.temperature))
      the_weight_grows

/-- **When δ > 1, even a bug's meaning is never certain.** Recall of the meaning levels
off at `L^(1/t) / (θ + L^(1/t))`, with `L = Σ'_{i ≥ 1} i^(-δ)`, which is below 1. The
uses decay so fast that their total stays bounded. Postulate and condition as in
`meaning_recall_at_every_decay`, with temperature > 0 and θ > 0. -/
theorem meaning_recall_levels_off
    (parameters : act_r_parameters)
    (h_temperature_is_positive : 0 < parameters.temperature)
    (h_blank_weight_is_positive : 0 < parameters.blank_weight)
    (h_decay_is_above_one : 1 < parameters.decay)
    (meaning : Item)
    (cue : Item)
    (h_the_cue_matches_the_meaning : (mismatches parameters.features cue meaning) = 0)
    : Tendsto
        (fun n : ℕ =>
          chance_of_recalling parameters (flights (fun _ => meaning) (n + 1)) cue meaning)
        atTop
        (𝓝 (((∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-parameters.decay)) ^ (1 / parameters.temperature))
          / (parameters.blank_weight
            + ((∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-parameters.decay))
                ^ (1 / parameters.temperature)))))
      ∧ ((((∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-parameters.decay)) ^ (1 / parameters.temperature))
          / (parameters.blank_weight
            + ((∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-parameters.decay))
                ^ (1 / parameters.temperature))))
          < 1)
  := by
    set limit_base_level := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-parameters.decay)
    have the_limit_is_not_negative : 0 ≤ limit_base_level :=
      tsum_nonneg (fun k => Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) (-parameters.decay))
    have the_limit_weight_is_not_negative :
        0 ≤ (limit_base_level ^ (1 / parameters.temperature))
      :=
        Real.rpow_nonneg the_limit_is_not_negative (1 / parameters.temperature)
    have the_base_level_converges :=
      (the_sum_converges parameters.decay h_decay_is_above_one).comp (tendsto_add_atTop_nat 1)
    have the_weight_converges :=
      the_base_level_converges.rpow_const
        (Or.inr (one_div_pos.mpr h_temperature_is_positive).le)
    have the_limit_total_is_positive :
        0 < (parameters.blank_weight + (limit_base_level ^ (1 / parameters.temperature)))
      := by linarith
    constructor
    · simp only [meaning_recall_at_every_decay parameters meaning cue
        h_the_cue_matches_the_meaning]
      exact the_weight_converges.div (the_weight_converges.const_add parameters.blank_weight)
        the_limit_total_is_positive.ne'
    · rw [div_lt_one the_limit_total_is_positive]
      -- bookkeeping: w < θ + w when θ > 0
      linarith

end cog.cockpit_real
