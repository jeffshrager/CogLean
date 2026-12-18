/-
The bridge: at decay = temperature = 1, the real memory is CogLib's.

CogLib's activation memory computes in exact rationals, and fixes decay and
temperature at 1. `chance_is_the_rational_chance` proves that the real
memory, at those settings, gives exactly the rational probabilities, cast to
the reals. So every theorem about the real memory is, at decay = temperature
= 1, a theorem about CogLib's; and where Cockpit already has the rational
theorem, the two proofs must agree:

* `number_recall_agrees` and `meaning_recall_agrees`: the closed forms of
  `experience.lean` at δ = t = 1 are Cockpit's `number_recall` and
  `meaning_recall`.
* `rational_recall_fades`: Cockpit's fading, as a limit, follows from
  `recall_fades_at_every_decay`.
* `rational_seeing_raises`: Cockpit's `seeing_raises` follows from
  `seeing_raises_recall`.

The bridge needs one condition that CogLib does not: each item is held by one
chunk (distinct codes). CogLib's studied memories always have it.
-/

import cockpit_real.experience
import Cockpit.Delay

set_option autoImplicit false

namespace cog.cockpit_real

open Cog Cog.Act Cog.Cockpit Cog.ACTR cog.actr Filter Topology Dist

/-- CogLib's parameters, read as ACT-R's with decay 1 and temperature 1. -/
def at_decay_one
    (rational_parameters : ActParams)
    : act_r_parameters
  :=
    { features := rational_parameters.fs
      decay := 1
      temperature := 1
      blank_weight := (rational_parameters.theta : ℝ)
      mismatch_factor := (rational_parameters.mu : ℝ) }

/-- At decay 1, a use of age `a` counts `a^(-1) = 1/a`, as in CogLib. -/
theorem base_level_at_decay_one
    (now : ℕ)
    (uses : List ℕ)
    : (base_level 1 now uses) = ((baseWeight now uses : ℚ) : ℝ)
  := by
    unfold base_level baseWeight
    rw [Rat.cast_list_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro used_at _
    simp only [Function.comp_apply, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    rw [Real.rpow_neg_one, one_div]

/-- At decay = temperature = 1, a chunk's real weight is its rational weight. -/
theorem chunk_weight_at_decay_one
    (rational_parameters : ActParams)
    (now : ℕ)
    (cue : Item)
    (chunk : Chunk)
    : (chunk_weight (at_decay_one rational_parameters) now cue chunk)
        = ((chunkWeight rational_parameters now cue chunk : ℚ) : ℝ)
  := by
    unfold chunk_weight chunkWeight
    simp only [at_decay_one, base_level_at_decay_one, div_one, Real.rpow_one, Rat.cast_mul,
      Rat.cast_pow]

/-- Summing real weights over chunks is casting the rational sum. -/
theorem summed_weights_at_decay_one
    (rational_parameters : ActParams)
    (now : ℕ)
    (cue : Item)
    (chunks : List Chunk)
    : ((chunks.map (chunk_weight (at_decay_one rational_parameters) now cue)).sum)
        = (((chunks.map (chunkWeight rational_parameters now cue)).sum : ℚ) : ℝ)
  := by
    rw [Rat.cast_list_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro chunk _
    exact chunk_weight_at_decay_one rational_parameters now cue chunk

/-- **The real memory contains the rational one.** At decay = temperature = 1, the
chance that the cue brings back `item` is exactly CogLib's probability, cast to the
reals. Condition: distinct codes (one chunk per item), and the item is in memory. -/
theorem chance_is_the_rational_chance
    (rational_parameters : ActParams)
    (memory : ActState)
    (h_one_chunk_per_item : (memory.chunks.map Chunk.code).Nodup)
    (cue : Item)
    (item : Item)
    (h_the_item_is_in_memory : ∃ chunk ∈ memory.chunks, chunk.code = item)
    : (chance_of_recalling (at_decay_one rational_parameters) memory cue item)
        = ((prob (retrieve rational_parameters memory cue) (· == some item) : ℚ) : ℝ)
  := by
    obtain ⟨chunk, h_it_is_in_memory, h_it_holds_the_item⟩ := h_the_item_is_in_memory
    rw [← h_it_holds_the_item]
    have the_item's_rational_weight :=
      sum_filter_code memory.chunks h_one_chunk_per_item
        (chunkWeight rational_parameters memory.now cue) chunk h_it_is_in_memory
    rw [prob_retrieve,
      strengthIn_of_nodup rational_parameters memory cue h_one_chunk_per_item chunk
        h_it_is_in_memory,
      total_of_nodup rational_parameters memory cue h_one_chunk_per_item]
    unfold chance_of_recalling weight_of_item total_weight
    rw [summed_weights_at_decay_one, summed_weights_at_decay_one, the_item's_rational_weight]
    simp only [at_decay_one, Rat.cast_div, Rat.cast_add]

/-! ### Cockpit's results, recovered -/

/-- **At δ = t = 1 the real closed form for today's number is Cockpit's.**
`1 / (θ + Σ_{i ≤ n+1} i^(-1))` is the cast of `1 / (θ + H (n+1))`. Proved by computing
the same chance two ways: `number_recall_at_every_decay` and Cockpit's
`number_recall`, joined by `chance_is_the_rational_chance`. -/
theorem number_recall_agrees
    (rational_parameters : ActParams)
    (today's_number : ℕ → Item)
    (h_a_different_number_every_flight :
      ∀ i j, ((today's_number i) = (today's_number j)) → (i = j))
    (cue : Item)
    (h_the_cue_matches_every_number :
      ∀ i, (mismatches rational_parameters.fs cue (today's_number i)) = 0)
    (n : ℕ)
    : (((1 / (rational_parameters.theta + (Act.harmonic (n + 1))) : ℚ) : ℝ))
        = 1 / ((rational_parameters.theta : ℝ) + (baseSpaced 1 (n + 1)))
  := by
    have one_chunk_per_item :=
      (flights_codes today's_number h_a_different_number_every_flight (n + 1)).1.nodup
    have today's_number_is_in_memory :
        ∃ chunk ∈ (flights today's_number (n + 1)).chunks, chunk.code = (today's_number n)
      :=
        ⟨⟨today's_number n, [n]⟩,
          flights_last today's_number h_a_different_number_every_flight n, rfl⟩
    have the_real_chance :=
      number_recall_at_every_decay (at_decay_one rational_parameters) today's_number
        h_a_different_number_every_flight cue h_the_cue_matches_every_number n
    rw [chance_is_the_rational_chance rational_parameters (flights today's_number (n + 1))
        one_chunk_per_item cue (today's_number n) today's_number_is_in_memory,
      number_recall rational_parameters today's_number h_a_different_number_every_flight cue
        h_the_cue_matches_every_number n] at the_real_chance
    simpa only [at_decay_one, div_one] using the_real_chance

/-- **At δ = t = 1 the real closed form for a bug's meaning is Cockpit's.** -/
theorem meaning_recall_agrees
    (rational_parameters : ActParams)
    (meaning : Item)
    (cue : Item)
    (h_the_cue_matches_the_meaning : (mismatches rational_parameters.fs cue meaning) = 0)
    (n : ℕ)
    : ((((Act.harmonic (n + 1)) / (rational_parameters.theta + (Act.harmonic (n + 1)))) : ℚ) : ℝ)
        = (baseSpaced 1 (n + 1)) / ((rational_parameters.theta : ℝ) + (baseSpaced 1 (n + 1)))
  := by
    have the_memory := flights_same meaning n
    have one_chunk_per_item :
        ((flights (fun _ => meaning) (n + 1)).chunks.map Chunk.code).Nodup
      := by
        rw [the_memory]
        exact List.nodup_singleton meaning
    have the_meaning_is_in_memory :
        ∃ chunk ∈ (flights (fun _ => meaning) (n + 1)).chunks, chunk.code = meaning
      := by
        rw [the_memory]
        exact ⟨⟨meaning, (List.range (n + 1)).reverse⟩, List.mem_singleton_self _, rfl⟩
    have the_real_chance :=
      meaning_recall_at_every_decay (at_decay_one rational_parameters) meaning cue
        h_the_cue_matches_the_meaning n
    rw [chance_is_the_rational_chance rational_parameters (flights (fun _ => meaning) (n + 1))
        one_chunk_per_item cue meaning the_meaning_is_in_memory,
      Cog.Cockpit.meaning_recall rational_parameters meaning cue h_the_cue_matches_the_meaning n]
      at the_real_chance
    simpa only [at_decay_one, div_one, Real.rpow_one] using the_real_chance

/-- **Cockpit's fading, as a limit.** With one chunk per item, the rational chance of
recalling `item` after an unrehearsed delay tends to 0: the real theorem at
δ = t = 1. Postulates as in Cockpit's `recall_fades` (μ ≥ 0, θ > 0). -/
theorem rational_recall_fades
    (rational_parameters : ActParams)
    (h_mismatch_factor_is_not_negative : 0 ≤ rational_parameters.mu)
    (h_blank_weight_is_positive : 0 < rational_parameters.theta)
    (memory : ActState)
    (h_nothing_is_in_the_future : Past memory)
    (h_one_chunk_per_item : (memory.chunks.map Chunk.code).Nodup)
    (cue : Item)
    (item : Item)
    (h_the_item_is_in_memory : ∃ chunk ∈ memory.chunks, chunk.code = item)
    : Tendsto
        (fun delay : ℕ =>
          ((prob (retrieve rational_parameters (idle delay memory) cue) (· == some item) : ℚ)
            : ℝ))
        atTop (𝓝 0)
  := by
    have the_real_memory_fades :=
      recall_fades_at_every_decay (at_decay_one rational_parameters) one_pos one_pos
        (Rat.cast_pos.mpr h_blank_weight_is_positive)
        (Rat.cast_nonneg.mpr h_mismatch_factor_is_not_negative)
        memory h_nothing_is_in_the_future cue item
    apply the_real_memory_fades.congr
    intro delay
    exact chance_is_the_rational_chance rational_parameters (idle delay memory)
      h_one_chunk_per_item cue item h_the_item_is_in_memory

/-- Seeing an item changes no chunk's code. -/
theorem seeing_keeps_the_codes
    (memory : ActState)
    (item : Item)
    (times_seen : ℕ)
    : ((rehearse memory item times_seen).chunks.map Chunk.code)
        = (memory.chunks.map Chunk.code)
  := by
    rw [seeing_is_seen_again, List.map_map]
    apply List.map_congr_left
    intro chunk _
    exact seen_again_keeps_the_item memory.now item times_seen chunk

/-- **Cockpit's `seeing_raises`, from the real theorem.** At δ = t = 1, seeing an item
raises CogLib's chance of recalling it. Conditions as in `seeing_raises_recall`, with
one chunk per item. -/
theorem rational_seeing_raises
    (rational_parameters : ActParams)
    (h_mismatch_factor_is_not_negative : 0 ≤ rational_parameters.mu)
    (h_blank_weight_is_positive : 0 < rational_parameters.theta)
    (memory : ActState)
    (h_the_clock_has_started : 1 ≤ memory.now)
    (h_one_chunk_per_item : (memory.chunks.map Chunk.code).Nodup)
    (cue : Item)
    (item : Item)
    (h_the_item_is_in_memory : ∃ chunk ∈ memory.chunks, chunk.code = item)
    (h_the_cue_does_not_rule_it_out :
      0 < (rational_parameters.mu ^ (mismatches rational_parameters.fs cue item)))
    (times_seen : ℕ)
    (h_seen_at_least_once : 1 ≤ times_seen)
    : (prob (retrieve rational_parameters memory cue) (· == some item))
        < (prob (retrieve rational_parameters (rehearse memory item times_seen) cue)
            (· == some item))
  := by
    have the_item_is_still_in_memory :
        ∃ chunk ∈ (rehearse memory item times_seen).chunks, chunk.code = item
      := by
        have it_is_a_code :
            item ∈ ((rehearse memory item times_seen).chunks.map Chunk.code)
          := by
            rw [seeing_keeps_the_codes]
            obtain ⟨chunk, h_it_is_in_memory, h_it_holds_the_item⟩ := h_the_item_is_in_memory
            exact h_it_holds_the_item ▸ List.mem_map_of_mem h_it_is_in_memory
        exact List.mem_map.mp it_is_a_code
    have still_one_chunk_per_item :
        ((rehearse memory item times_seen).chunks.map Chunk.code).Nodup
      := by
        rw [seeing_keeps_the_codes]
        exact h_one_chunk_per_item
    have the_real_chance_rises :=
      seeing_raises_recall (at_decay_one rational_parameters) one_pos
        (Rat.cast_pos.mpr h_blank_weight_is_positive)
        (Rat.cast_nonneg.mpr h_mismatch_factor_is_not_negative)
        memory h_the_clock_has_started cue item h_the_item_is_in_memory
        (by
          simp only [at_decay_one]
          exact_mod_cast h_the_cue_does_not_rule_it_out)
        times_seen h_seen_at_least_once
    rw [chance_is_the_rational_chance rational_parameters memory h_one_chunk_per_item cue item
        h_the_item_is_in_memory,
      chance_is_the_rational_chance rational_parameters (rehearse memory item times_seen)
        still_one_chunk_per_item cue item the_item_is_still_in_memory]
      at the_real_chance_rises
    exact Rat.cast_lt.mp the_real_chance_rises

end cog.cockpit_real
