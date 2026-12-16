/-
Experience: a speed bug changes the pilot's task, not the pilot's memory.

Hutchins (1995, pp. 281-283): "Speed bugs do not help pilots remember
speeds". Without bugs a pilot must remember the speeds themselves; with them,
only what each bug means. The speeds differ with the landing weight, so they
change from flight to flight. The meanings never change.

Postulate: activation memory (decay 1), as in `Cockpit/Delay`. Conditions:
one use per flight, the test comes one step after the last use, and, for the
speeds, they differ on every flight and the cue does not tell flights apart.

* `number_recall`: today's number is recalled with chance `1 / (θ + H n)` on
  the `n`-th flight. Every earlier flight's number competes with it
  (proactive interference).
* `meaning_recall`: a bug's meaning is recalled with chance `H n / (θ + H n)`.
* `experience_diverges`: so with enough flights the first falls below any
  positive level, and the second rises above any level below 1.
* `separated_recall`: the condition on the cue is needed. If the cue singles
  out today's flight, earlier flights do no harm.

Hutchins does not say this. It is a prediction from his account of the two
tasks together with a theory of memory.
-/

import Cockpit.Delay

namespace Cog.Cockpit

open Dist Cog.Act

/-! ### Memories whose codes are distinct -/

theorem sum_filter_code (cs : List Chunk) (h : (cs.map Chunk.code).Nodup) (g : Chunk → Rat) :
    ∀ c ∈ cs, ((cs.filter fun c' => c'.code == c.code).map g).sum = g c := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons a cs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    intro c hc
    rcases List.mem_cons.mp hc with e | e
    · subst e
      have : cs.filter (fun c' => c'.code == c.code) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c' hc' he
        exact h.1 (by simp at he; rw [← he]; exact List.mem_map_of_mem hc')
      simp [this]; grind
    · have hne : (a.code == c.code) = false := by
        simp only [beq_eq_false_iff_ne]
        intro he; exact h.1 (by rw [he]; exact List.mem_map_of_mem e)
      rw [List.filter_cons, hne]; simpa using ih h.2 c e

theorem strengthIn_map_true (cs : List Chunk) (w : Option Item → Rat) :
    strengthIn (cs.map fun c => some c.code) w (fun _ => true) =
      (cs.map fun c => w (some c.code)).sum := by
  induction cs with
  | nil => simp [strengthIn]
  | cons c cs ih => simp [strengthIn, ih]

/-- With distinct codes, the total weight is the failure weight and one
weight per chunk. -/
theorem total_of_nodup (P : ActParams) (s : ActState) (x : Item)
    (h : (s.chunks.map Chunk.code).Nodup) :
    total (outcomes s) (weight P s x) =
      P.theta + (s.chunks.map (chunkWeight P s.now x)).sum := by
  simp only [total, outcomes, strengthIn, strengthIn_map_true, ite_true]
  have : (s.chunks.map fun c => weight P s x (some c.code)) =
      s.chunks.map (chunkWeight P s.now x) := by
    apply List.map_congr_left
    intro c hc
    exact sum_filter_code s.chunks h (chunkWeight P s.now x) c hc
  rw [this]; rfl

theorem strengthIn_of_nodup (P : ActParams) (s : ActState) (x : Item)
    (h : (s.chunks.map Chunk.code).Nodup) (c : Chunk) (hc : c ∈ s.chunks) :
    strengthIn (outcomes s) (weight P s x) (· == some c.code) = chunkWeight P s.now x c := by
  rw [strengthIn_eq_count]
  have h1 : ((outcomes s).filter (· == some c.code)).length = 1 := by
    simp only [outcomes]
    rw [List.filter_cons]
    simp only [show ((none : Option Item) == some c.code) = false from rfl]
    simp only [Bool.false_eq_true, ite_false]
    rw [← List.countP_eq_length_filter, List.countP_map]
    have : List.countP ((· == some c.code) ∘ fun c : Chunk => some c.code) s.chunks =
        List.count c.code (s.chunks.map Chunk.code) := by
      rw [List.count, List.countP_map]; rfl
    rw [this]
    have hm : c.code ∈ s.chunks.map Chunk.code := List.mem_map_of_mem hc
    have := List.nodup_iff_count.mp h c.code
    have := List.count_pos_iff.mpr hm
    omega
  rw [h1]
  have : weight P s x (some c.code) = chunkWeight P s.now x c :=
    sum_filter_code s.chunks h (chunkWeight P s.now x) c hc
  rw [this]; simp

/-! ### One new code per flight -/

/-- A memory in which each code was used once, one per time step. -/
structure OncePerStep (s : ActState) : Prop where
  nodup : (s.chunks.map Chunk.code).Nodup
  uses : s.chunks.flatMap Chunk.uses = List.range s.now

theorem study_fresh (s : ActState) (x : Item) (h : x ∉ s.chunks.map Chunk.code) :
    study s x = ⟨s.now + 1, s.chunks ++ [⟨x, [s.now]⟩]⟩ := by
  have : ∀ cs : List Chunk, x ∉ cs.map Chunk.code →
      addUse s.now x cs = cs ++ [⟨x, [s.now]⟩] := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro h
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [addUse, List.cons_append]
      rw [ite_eq_right_of_eq_false _ _ (by simp; exact fun e => h.1 e.symm), ih h.2]
  simp only [study, this _ h]

theorem OncePerStep.study {s : ActState} (hs : OncePerStep s) (x : Item)
    (h : x ∉ s.chunks.map Chunk.code) : OncePerStep (Act.study s x) := by
  rw [study_fresh s x h]
  refine ⟨?_, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨hs.nodup, by simp, ?_⟩
    intro a ha b hb e
    simp at hb; subst hb; subst e; exact h ha
  · simp [List.flatMap_append, hs.uses, List.range_succ]

theorem sum_baseWeight (now : Nat) (cs : List Chunk) :
    (cs.map fun c => baseWeight now c.uses).sum = baseWeight now (cs.flatMap Chunk.uses) := by
  induction cs with
  | nil => simp [baseWeight]
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.flatMap_cons]
    simp [baseWeight, List.sum_append]

/-- Memory after flights with codes `f 0, …, f (n-1)`, one use each. -/
def flights (f : Nat → Item) : Nat → ActState
  | 0 => ⟨0, []⟩
  | n + 1 => study (flights f n) (f n)

theorem flights_codes (f : Nat → Item) (hf : ∀ i j, f i = f j → i = j) (n : Nat) :
    OncePerStep (flights f n) ∧ (flights f n).now = n ∧
      ∀ c ∈ (flights f n).chunks, ∃ i, i < n ∧ c.code = f i := by
  induction n with
  | zero => exact ⟨⟨by simp [flights], by simp [flights]⟩, rfl, by simp [flights]⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hnew : f n ∉ (flights f n).chunks.map Chunk.code := by
      intro h
      obtain ⟨c, hc, he⟩ := List.mem_map.mp h
      obtain ⟨i, hi, hi'⟩ := h3 c hc
      have := hf i n (by rw [← hi', he]); omega
    refine ⟨h1.study _ hnew, by simp [flights, study, h2], ?_⟩
    intro c hc
    simp only [flights, study_fresh _ _ hnew, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | hc
    · obtain ⟨i, hi, he⟩ := h3 c hc; exact ⟨i, by omega, he⟩
    · subst hc; exact ⟨n, by omega, rfl⟩

/-- The last flight's code is in memory, used one step ago. -/
theorem flights_last (f : Nat → Item) (hf : ∀ i j, f i = f j → i = j) (n : Nat) :
    (⟨f n, [n]⟩ : Chunk) ∈ (flights f (n + 1)).chunks := by
  obtain ⟨_, h2, h3⟩ := flights_codes f hf n
  have hnew : f n ∉ (flights f n).chunks.map Chunk.code := by
    intro h
    obtain ⟨c, hc, he⟩ := List.mem_map.mp h
    obtain ⟨i, hi, hi'⟩ := h3 c hc
    have := hf i n (by rw [← hi', he]); omega
  simp [flights, study_fresh _ _ hnew, h2]

theorem baseWeight_last (n : Nat) : baseWeight (n + 1) [n] = 1 := by
  simp [baseWeight, show n + 1 - n = 1 by omega]; decide +kernel

/-- **Recalling today's number, on the `n+1`-st flight: `1 / (θ + H (n+1))`.**
Postulate: activation memory. Conditions: a different number on every
flight, and a cue that matches them all equally. -/
theorem number_recall (P : ActParams) (f : Nat → Item) (hf : ∀ i j, f i = f j → i = j)
    (x : Item) (hx : ∀ i, mismatches P.fs x (f i) = 0) (n : Nat) :
    prob (retrieve P (flights f (n + 1)) x) (· == some (f n)) = 1 / (P.theta + harmonic (n + 1)) := by
  obtain ⟨h1, h2, h3⟩ := flights_codes f hf (n + 1)
  have hl := flights_last f hf n
  have hw : ∀ c ∈ (flights f (n + 1)).chunks,
      chunkWeight P (flights f (n + 1)).now x c = baseWeight (n + 1) c.uses := by
    intro c hc
    obtain ⟨i, _, he⟩ := h3 c hc
    simp [chunkWeight, h2, he, hx]
  have hs := strengthIn_of_nodup P _ x h1.nodup _ hl
  rw [hw _ hl, baseWeight_last] at hs
  rw [prob_retrieve, hs, total_of_nodup P _ x h1.nodup, List.map_congr_left hw, sum_baseWeight,
    h1.uses, h2, baseWeight_spaced]

/-- **The condition on the cue is needed.** If today's number is the only one
the cue matches, and mismatches are excluded outright (`μ = 0`), recall
after any number of flights is what it was on the first: `1 / (θ + 1)`. -/
theorem separated_recall (P : ActParams) (hμ : P.mu = 0) (f : Nat → Item)
    (hf : ∀ i j, f i = f j → i = j) (x : Item) (n : Nat) (hn : mismatches P.fs x (f n) = 0)
    (hx : ∀ i, i < n → mismatches P.fs x (f i) ≠ 0) :
    prob (retrieve P (flights f (n + 1)) x) (· == some (f n)) = 1 / (P.theta + 1) := by
  obtain ⟨h1, h2, h3⟩ := flights_codes f hf n
  obtain ⟨k1, k2, _⟩ := flights_codes f hf (n + 1)
  have hnew : f n ∉ (flights f n).chunks.map Chunk.code := by
    intro h
    obtain ⟨c, hc, he⟩ := List.mem_map.mp h
    obtain ⟨i, hi, hi'⟩ := h3 c hc
    have := hf i n (by rw [← hi', he]); omega
  have hlast : chunkWeight P (flights f (n + 1)).now x ⟨f n, [n]⟩ = 1 := by
    simp [chunkWeight, k2, hn, baseWeight_last]
  have hs := strengthIn_of_nodup P _ x k1.nodup _ (flights_last f hf n)
  rw [hlast] at hs
  have hold : ∀ now, ∀ c ∈ (flights f n).chunks, chunkWeight P now x c = 0 := by
    intro now c hc
    obtain ⟨i, hi, he⟩ := h3 c hc
    have := hx i hi
    obtain ⟨k, hk⟩ : ∃ k, mismatches P.fs x (f i) = k + 1 := ⟨_, (Nat.succ_pred this).symm⟩
    simp [chunkWeight, he, hk, hμ, Rat.pow_succ]
  have hzero : ∀ now, ((flights f n).chunks.map (chunkWeight P now x)).sum = 0 := by
    intro now
    have := hold now
    generalize (flights f n).chunks = cs at this
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp [this c List.mem_cons_self, ih fun a ha => this a (List.mem_cons_of_mem _ ha)]
      decide +kernel
  have hch : (flights f (n + 1)).chunks = (flights f n).chunks ++ [⟨f n, [n]⟩] := by
    simp [flights, study_fresh _ _ hnew, h2]
  rw [prob_retrieve, hs, total_of_nodup P _ x k1.nodup]
  rw [hch, List.map_append, List.sum_append, hzero]
  simp [hlast]
  congr 1; grind

/-! ### The same code on every flight -/

theorem flights_same (m : Item) (n : Nat) :
    flights (fun _ => m) (n + 1) = ⟨n + 1, [⟨m, (List.range (n + 1)).reverse⟩]⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [flights, ih]
    simp [study, addUse, List.range_succ]

theorem baseWeight_reverse (now : Nat) (uses : List Nat) :
    baseWeight now uses.reverse = baseWeight now uses := by
  induction uses with
  | nil => rfl
  | cons t ts ih =>
    simp only [baseWeight, List.reverse_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.map_nil, List.sum_nil] at ih ⊢
    rw [ih]; grind

/-- **Recalling a bug's meaning, on the `n+1`-st flight:
`H (n+1) / (θ + H (n+1))`.** Postulate: activation memory. Condition: the
meaning is the same on every flight, and the cue matches it. -/
theorem meaning_recall (P : ActParams) (m x : Item) (hx : mismatches P.fs x m = 0) (n : Nat) :
    prob (retrieve P (flights (fun _ => m) (n + 1)) x) (· == some m) =
      harmonic (n + 1) / (P.theta + harmonic (n + 1)) := by
  have hb : baseWeight (n + 1) (List.range (n + 1)).reverse = harmonic (n + 1) := by
    rw [baseWeight_reverse, baseWeight_spaced]
  have hnd : ((flights (fun _ => m) (n + 1)).chunks.map Chunk.code).Nodup := by
    rw [flights_same]; simp
  have hc : (⟨m, (List.range (n + 1)).reverse⟩ : Chunk) ∈ (flights (fun _ => m) (n + 1)).chunks := by
    rw [flights_same]; simp
  have hs := strengthIn_of_nodup P _ x hnd _ hc
  rw [prob_retrieve, hs, total_of_nodup P _ x hnd, flights_same]
  simp [chunkWeight, hb, hx]
  congr 1; grind

/-! ### Experience -/

theorem harmonic_mono {a b : Nat} (h : a ≤ b) : harmonic a ≤ harmonic b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Rat.le_refl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · have := ih (by omega); have := harmonic_lt_succ b; grind
    · have : a = b + 1 := by omega
      subst this; exact Rat.le_refl

/-- **Each flight makes today's number harder to recall, and a bug's meaning
easier.** Same postulate and conditions as `number_recall` and
`meaning_recall`, with a positive failure weight. -/
theorem experience_monotone (P : ActParams) (hθ : 0 < P.theta) (f : Nat → Item)
    (hf : ∀ i j, f i = f j → i = j) (x : Item) (hx : ∀ i, mismatches P.fs x (f i) = 0)
    (m x' : Item) (hm : mismatches P.fs x' m = 0) (n : Nat) :
    prob (retrieve P (flights f (n + 2)) x) (· == some (f (n + 1))) <
        prob (retrieve P (flights f (n + 1)) x) (· == some (f n)) ∧
      prob (retrieve P (flights (fun _ => m) (n + 1)) x') (· == some m) <
        prob (retrieve P (flights (fun _ => m) (n + 2)) x') (· == some m) := by
  rw [number_recall P f hf x hx, number_recall P f hf x hx, meaning_recall P m x' hm,
    meaning_recall P m x' hm]
  have h1 := harmonic_lt_succ (n + 1)
  have h0 := harmonic_pos (n + 1) (by omega)
  have h2 := Rat.mul_lt_mul_of_pos_left h1 hθ
  constructor
  · apply Phenomena.div_lt_div_cross (by grind) (by grind); grind
  · apply Phenomena.div_lt_div_cross (by grind) (by grind); grind

/-- **Experience pulls the two tasks apart.** For any margin `r`, a pilot with
enough flights recalls today's number with chance below `r`, and the meaning
of a bug with chance above `1 - r`. The bug doesn't improve the pilot's
memory; it gives the pilot a task that experience helps, in place of one
that experience harms. Postulate: activation memory, with a positive failure
weight. Conditions: the numbers differ on every flight and the cue matches
them all; the meaning never changes. A prediction, not a claim of
Hutchins's. -/
theorem experience_diverges (P : ActParams) (hθ : 0 < P.theta) (f : Nat → Item)
    (hf : ∀ i j, f i = f j → i = j) (x : Item) (hx : ∀ i, mismatches P.fs x (f i) = 0)
    (m x' : Item) (hm : mismatches P.fs x' m = 0) (r : Rat) (hr : 0 < r) :
    ∃ N, ∀ n, N ≤ n →
      prob (retrieve P (flights f (n + 1)) x) (· == some (f n)) < r ∧
        1 - r < prob (retrieve P (flights (fun _ => m) (n + 1)) x') (· == some m) := by
  obtain ⟨N, _, _, hN⟩ := harmonic_unbounded ((1 + P.theta) / r) 0
  refine ⟨N, fun n hn => ?_⟩
  rw [number_recall P f hf x hx, meaning_recall P m x' hm]
  have h1 := harmonic_mono (show N ≤ n + 1 by omega)
  have h2 : (1 + P.theta) / r < harmonic (n + 1) := by grind
  have h3 := Rat.mul_lt_mul_of_pos_right h2 hr
  have hr' : r ≠ 0 := by grind
  have e : (1 + P.theta) / r * r = 1 + P.theta := by grind
  rw [e] at h3
  have hH := harmonic_pos (n + 1) (by omega)
  have hrθ := Rat.mul_pos hr hθ
  have hD : P.theta + harmonic (n + 1) ≠ 0 := by grind
  constructor
  · apply div_lt_of_lt_mul (by grind); grind
  · have h4 : P.theta / (P.theta + harmonic (n + 1)) < r := by
      apply div_lt_of_lt_mul (by grind); grind
    have e2 : harmonic (n + 1) / (P.theta + harmonic (n + 1)) =
        1 - P.theta / (P.theta + harmonic (n + 1)) := by grind
    rw [e2]; grind

/-! ### The conditions can be met -/

/-- A cue feature shared by every flight, then a code of its own for each. -/
def exampleFlights (i : Nat) : Item := true :: List.replicate i true

theorem exampleFlights_ok (P : ActParams) (hP : P.fs = [0]) :
    (∀ i j, exampleFlights i = exampleFlights j → i = j) ∧
      ∀ i, mismatches P.fs [true] (exampleFlights i) = 0 := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · have := congrArg List.length h; simpa [exampleFlights] using this
  · simp [hP, mismatches, exampleFlights, Item.feat]

/-- With failure weight 1/2, after ten flights: the number is recalled less
than three times in ten, the meaning more than eight. -/
theorem tenFlights_values :
    let P : ActParams := ⟨[0], 1 / 2, 1 / 2⟩
    prob (retrieve P (flights exampleFlights 10) [true]) (· == some (exampleFlights 9)) < 3 / 10 ∧
      8 / 10 < prob (retrieve P (flights (fun _ => [true, true]) 10) [true]) (· == some [true, true]) := by
  decide +kernel

end Cog.Cockpit
