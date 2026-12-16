/-
Delay: why the memory for speeds is outside the pilots.

Hutchins (1995, p. 286): a theory of individual memory explains "not how this
system works, but why this system must contain so many components" external to
the pilots. The speeds are worked out 25 to 30 minutes before landing, when
there is time, and used when there is not (pp. 272, 285).

Postulate: a pilot's memory is CogLib's activation memory (decay 1), with a
positive failure weight. Condition: no rehearsal during the delay.

* `recall_le`: after a delay `d`, recall is at most `C / (θ d)`, with `C`
  fixed by how often the value was used.
* `recall_fades`: so recall falls below any positive level, for any history.
* `crew_fades`: so does the chance that any pilot of a crew recalls it.
* `enduring_beats_crew`: so any enduring medium that can be read at all
  eventually beats any crew of fading memories.
* `seeing_raises`, `seeing_lowers_others`: seeing a value restores it in
  memory (p. 278), at the expense of every other, right or wrong. The second
  half is taken up in `Cockpit/Coupling`.
-/

import Cockpit.Media
import CogLib.Process.Practice

namespace Cog.Cockpit

open Dist Cog.Act

/-! ### Rational arithmetic -/

theorem exists_nat_gt (q : Rat) : ∃ n : Nat, q < (n : Rat) := by
  obtain ⟨n, _, _, h⟩ := harmonic_unbounded q 0
  refine ⟨n, ?_⟩
  have : ∀ m : Nat, harmonic m ≤ (m : Rat) := by
    intro m
    induction m with
    | zero => simp [harmonic]
    | succ m ih =>
      have := inv_succ_anti (Nat.zero_le m)
      rw [harmonic_succ, Rat.natCast_add]
      simp at this ⊢
      grind
  have := this n
  grind

theorem div_lt_of_lt_mul {a b r : Rat} (hb : 0 < b) (h : a < r * b) : a / b < r := by
  have hb' : b ≠ 0 := by grind
  have e : a / b = a * b⁻¹ := by grind
  have e2 : r = r * b * b⁻¹ := by grind
  rw [e, e2]
  exact Rat.mul_lt_mul_of_pos_right h (Rat.inv_pos.mpr hb)

/-! ### Recall after a delay -/

/-- The uses of `y`, counted over its chunks. -/
def usesOf (s : ActState) (y : Item) : Nat :=
  ((s.chunks.filter fun c => c.code == y).map fun c => c.uses.length).sum

/-- No use lies in the future. -/
def Past (s : ActState) : Prop := ∀ c ∈ s.chunks, ∀ t ∈ c.uses, t ≤ s.now

theorem baseWeight_le (now d : Nat) (uses : List Nat) (h : ∀ t ∈ uses, t ≤ now) (hd : 1 ≤ d) :
    baseWeight (now + d) uses ≤ (uses.length : Rat) / (d : Rat) := by
  have hd0 : (0 : Rat) < (d : Rat) := by
    have := cast_le hd; simp at this; grind
  induction uses with
  | nil => simp [baseWeight]; grind
  | cons t ts ih =>
    have ih := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    have ht := h t List.mem_cons_self
    have hle : (d : Rat) ≤ ((now + d - t : Nat) : Rat) := cast_le (by omega)
    have h1 : 1 / ((now + d - t : Nat) : Rat) ≤ 1 / (d : Rat) :=
      div_le_div_cross (by grind) hd0 (by grind)
    simp only [baseWeight, List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add] at ih ⊢
    have e : ((ts.length : Rat) + ((1 : Nat) : Rat)) / (d : Rat) =
        (ts.length : Rat) / (d : Rat) + 1 / (d : Rat) := by
      simp; grind
    rw [e]; grind

theorem baseOf_wait_le (s : ActState) (y : Item) (d : Nat) (hs : Past s) (hd : 1 ≤ d) :
    baseOf (idle d s) y ≤ (usesOf s y : Rat) / (d : Rat) := by
  simp only [baseOf, usesOf, idle]
  have hp : ∀ c ∈ s.chunks.filter (fun c => c.code == y), ∀ t ∈ c.uses, t ≤ s.now :=
    fun c hc => hs c (List.mem_filter.mp hc).1
  generalize s.chunks.filter (fun c => c.code == y) = cs at hp ⊢
  induction cs with
  | nil => simp; grind
  | cons c cs ih =>
    have ih := ih fun c' h' => hp c' (List.mem_cons_of_mem _ h')
    have h1 := baseWeight_le s.now d c.uses (hp c List.mem_cons_self) hd
    simp only [List.map_cons, List.sum_cons, Rat.natCast_add]
    grind

theorem strengthIn_eq_count (as : List (Option Item)) (w : Option Item → Rat) (y : Item) :
    strengthIn as w (· == some y) = ((as.filter (· == some y)).length : Rat) * w (some y) := by
  induction as with
  | nil => simp [strengthIn]
  | cons a as ih =>
    simp only [strengthIn, ih]
    by_cases h : a = some y
    · subst h; simp [Rat.natCast_add]; grind
    · simp [h]; grind

theorem pow_le_one' (m : Rat) (h0 : 0 ≤ m) (h1 : m ≤ 1) : ∀ k : Nat, m ^ k ≤ 1
  | 0 => by simp
  | k + 1 => by
    rw [Rat.pow_succ]
    have ih := pow_le_one' m h0 h1 k
    have := Rat.mul_le_mul_of_nonneg_right ih h0
    grind

theorem baseOf_nonneg (s : ActState) (y : Item) : 0 ≤ baseOf s y := by
  simp only [baseOf]
  generalize s.chunks.filter (fun c => c.code == y) = cs
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have := baseWeight_nonneg s.now c.uses
    simp only [List.map_cons, List.sum_cons]; grind

theorem theta_le_total (P : ActParams) (hμ : 0 ≤ P.mu) (hθ : 0 < P.theta) (s : ActState) (x : Item) :
    P.theta ≤ total (outcomes s) (weight P s x) := by
  have := strengthIn_nonneg (s.chunks.map fun c => some c.code) (weight P s x) (fun _ => true)
    (weight_nonneg P hμ (by grind) s x)
  simp only [total, outcomes, strengthIn, weight, ite_true] at this ⊢
  grind

/-- How many outcomes of retrieval are `y` (1 in any studied memory), times
how often `y` was used. -/
def recallConst (s : ActState) (y : Item) : Rat :=
  (((outcomes s).filter (· == some y)).length : Rat) * (usesOf s y : Rat)

/-- **Recall after a delay is at most `C / (θ d)`**, whatever else is in
memory and whatever the probe. Postulates: activation memory, with a positive
failure weight. Condition: nothing is rehearsed during the delay. -/
theorem recall_le (P : ActParams) (hμ : 0 ≤ P.mu) (hμ1 : P.mu ≤ 1) (hθ : 0 < P.theta)
    (s : ActState) (hs : Past s) (x y : Item) (d : Nat) (hd : 1 ≤ d) :
    (recallMedium P x).pRead s y d ≤ recallConst s y / (P.theta * (d : Rat)) := by
  have hd0 : (0 : Rat) < (d : Rat) := by
    have := cast_le hd; simp at this; grind
  simp only [Medium.pRead, recallMedium, prob_retrieve, strengthIn_eq_count, weight_some_eq]
  have hT := theta_le_total P hμ hθ (idle d s) x
  have hb := baseOf_wait_le s y d hs hd
  have hb0 := baseOf_nonneg (idle d s) y
  have hm := pow_le_one' P.mu hμ hμ1 (mismatches P.fs x y)
  have hm0 : 0 ≤ P.mu ^ mismatches P.fs x y := Rat.pow_nonneg hμ
  have hw : baseOf (idle d s) y * P.mu ^ mismatches P.fs x y ≤ (usesOf s y : Rat) / (d : Rat) := by
    have := Rat.mul_le_mul_of_nonneg_left hm hb0
    grind
  have hc : (0 : Rat) ≤ (((outcomes s).filter (· == some y)).length : Rat) := Rat.natCast_nonneg
  have ho : outcomes (idle d s) = outcomes s := rfl
  rw [ho] at hT ⊢
  have h1 := Rat.mul_le_mul_of_nonneg_left hw hc
  apply div_le_div_cross (by grind) (Rat.mul_pos hθ hd0)
  have hu : (0 : Rat) ≤ (usesOf s y : Rat) := Rat.natCast_nonneg
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.mul_pos hθ hd0))
  have h3 := Rat.mul_le_mul_of_nonneg_left hT (Rat.mul_nonneg hc hu)
  have hd' : (d : Rat) ≠ 0 := by grind
  have e : (((outcomes s).filter (· == some y)).length : Rat) * ((usesOf s y : Rat) / (d : Rat)) *
      (P.theta * (d : Rat)) =
      (((outcomes s).filter (· == some y)).length : Rat) * (usesOf s y : Rat) * P.theta := by grind
  rw [e] at h2
  simp only [recallConst]
  exact Rat.le_trans h2 h3

/-- **Unrehearsed memory fades**, from any history: for any level of
reliability there is a delay beyond which recall is below it. Postulates:
activation memory, with a positive failure weight. Condition: no rehearsal
during the delay. -/
theorem recall_fades (P : ActParams) (hμ : 0 ≤ P.mu) (hμ1 : P.mu ≤ 1) (hθ : 0 < P.theta)
    (s : ActState) (hs : Past s) (x : Item) : FadesFrom (recallMedium P x) s := by
  intro y r hr
  obtain ⟨n, hn⟩ := exists_nat_gt (recallConst s y / (r * P.theta))
  refine ⟨n + 1, fun d hd => ?_⟩
  have hd0 : (0 : Rat) < (d : Rat) := by
    have := cast_le (show 1 ≤ d by omega); simp at this; grind
  have hrt := Rat.mul_pos hr hθ
  have h := recall_le P hμ hμ1 hθ s hs x y d (by omega)
  have hnd : (n : Rat) ≤ (d : Rat) := cast_le (by omega)
  have : recallConst s y / (P.theta * (d : Rat)) < r := by
    apply div_lt_of_lt_mul (Rat.mul_pos hθ hd0)
    have h1 : recallConst s y / (r * P.theta) < (d : Rat) := by grind
    have h2 := Rat.mul_lt_mul_of_pos_right h1 hrt
    have hne : r * P.theta ≠ 0 := by grind
    have e : recallConst s y / (r * P.theta) * (r * P.theta) = recallConst s y := by grind
    rw [e] at h2; grind
  grind

/-- Studying keeps every use in the past. -/
theorem past_study (s : ActState) (x : Item) (hs : Past s) : Past (study s x) := by
  have key : ∀ cs : List Chunk, (∀ c ∈ cs, ∀ t ∈ c.uses, t ≤ s.now) →
      ∀ c ∈ addUse s.now x cs, ∀ t ∈ c.uses, t ≤ s.now + 1 := by
    intro cs
    induction cs with
    | nil => intro _ c hc t ht; simp [addUse] at hc; subst hc; simp at ht; omega
    | cons c cs ih =>
      intro h c' hc' t ht
      simp only [addUse] at hc'
      split at hc'
      · rcases List.mem_cons.mp hc' with e | e
        · subst e
          rcases List.mem_cons.mp ht with e | e
          · omega
          · have := h c List.mem_cons_self t e; omega
        · have := h c' (List.mem_cons_of_mem _ e) t ht; omega
      · rcases List.mem_cons.mp hc' with e | e
        · subst e; have := h c' List.mem_cons_self t ht; omega
        · exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) c' e t ht
  exact key s.chunks hs

/-! ### Crews -/

/-- Everyone reads, each from their own medium, independently. -/
def readAll {V : Type} : List (Dist (Option V)) → Dist (List (Option V))
  | [] => Dist.pure []
  | d :: ds => Dist.bind d fun o => Dist.bind (readAll ds) fun os => Dist.pure (o :: os)

/-- The chance that at least one of them reads `v`. -/
def pAny {V : Type} [BEq V] (ds : List (Dist (Option V))) (v : V) : Rat :=
  prob (readAll ds) fun os => os.any (· == some v)

/-- A reading that fades: what a member of a crew can report of `v` after a
delay falls below every positive level. -/
def Fading {V : Type} [BEq V] (m : Nat → Dist (Option V)) (v : V) : Prop :=
  ∀ r : Rat, 0 < r → ∃ D, ∀ d, D ≤ d → prob (m d) (· == some v) < r

/-- A proper distribution. -/
def Proper {α : Type} (d : Dist α) : Prop := Nonneg d ∧ mass d = 1

theorem proper_readAll {V : Type} (ds : List (Dist (Option V))) (h : ∀ d ∈ ds, Proper d) :
    Proper (readAll ds) := by
  induction ds with
  | nil => exact ⟨nonneg_pure _, mass_pure _⟩
  | cons d ds ih =>
    obtain ⟨h1, h2⟩ := h d List.mem_cons_self
    obtain ⟨i1, i2⟩ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    exact ⟨nonneg_bind _ _ h1 fun _ => nonneg_bind _ _ i1 fun _ => nonneg_pure _,
      mass_bind _ _ h2 fun _ => mass_bind _ _ i2 fun _ => mass_pure _⟩

/-- The chance that anyone reads `v` is at most the sum of their chances. -/
theorem pAny_cons_le {V : Type} [BEq V] (d : Dist (Option V)) (ds : List (Dist (Option V))) (v : V)
    (hd : Proper d) (hds : ∀ e ∈ ds, Proper e) :
    pAny (d :: ds) v ≤ prob d (· == some v) + pAny ds v := by
  obtain ⟨hn, hm⟩ := proper_readAll ds hds
  have key : ∀ o : Option V,
      prob (Dist.bind (readAll ds) fun os => Dist.pure (o :: os)) (fun os => os.any (· == some v)) =
        if (o == some v) then 1 else pAny ds v := by
    intro o
    rw [prob_bind_pure]
    cases h : (o == some v)
    · simp [h, pAny]
    · simp only [List.any_cons, h, Bool.true_or, ite_true]; exact hm
  have h0 : 0 ≤ pAny ds v := prob_nonneg _ _ hn
  simp only [pAny, readAll]
  obtain ⟨hdn, hdm⟩ := hd
  have hb : ∀ e : Dist (Option V), Nonneg e →
      prob (Dist.bind e fun o => Dist.bind (readAll ds) fun os => Dist.pure (o :: os))
        (fun os => os.any (· == some v)) ≤ prob e (· == some v) + mass e * pAny ds v := by
    intro e
    induction e with
    | nil => intro _; simp [Dist.bind, prob, mass]; grind
    | cons x e ih =>
      intro he
      obtain ⟨o, p⟩ := x
      have hp : 0 ≤ p := he _ List.mem_cons_self
      have ih := ih fun y hy => he y (List.mem_cons_of_mem _ hy)
      rw [prob_bind_cons, key]
      have hpp := Rat.mul_nonneg hp h0
      simp only [prob, mass] at ih ⊢
      by_cases h : (o == some v) = true <;> simp [h] <;> grind
  have := hb d hdn
  rw [hdm] at this
  simp only [pAny] at this
  grind

/-- **More heads don't help.** If every member's memory fades, so does the
chance that any of them has the value, however many they are. -/
theorem crew_fades {V : Type} [BEq V] (v : V) (ms : List (Nat → Dist (Option V)))
    (hp : ∀ m ∈ ms, ∀ d, Proper (m d)) (hf : ∀ m ∈ ms, Fading m v) :
    ∀ r : Rat, 0 < r → ∃ D, ∀ d, D ≤ d → pAny (ms.map fun m => m d) v < r := by
  induction ms with
  | nil =>
    intro r hr
    refine ⟨0, fun d _ => ?_⟩
    simp only [List.map_nil, pAny, readAll, prob_pure, List.any_nil]; exact hr
  | cons m ms ih =>
    intro r hr
    have hr2 : 0 < r / 2 := by grind
    obtain ⟨D1, h1⟩ := hf m List.mem_cons_self (r / 2) hr2
    obtain ⟨D2, h2⟩ := ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
      (fun a ha => hf a (List.mem_cons_of_mem _ ha)) (r / 2) hr2
    refine ⟨max D1 D2, fun d hd => ?_⟩
    have a1 := h1 d (by omega)
    have a2 := h2 d (by omega)
    have := pAny_cons_le (m d) (ms.map fun m => m d) v (hp m List.mem_cons_self d) (by
      intro e he
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp he
      exact hp m' (List.mem_cons_of_mem _ hm') d)
    simp only [List.map_cons]
    grind

/-- **Any enduring medium eventually beats any crew of fading memories.** If
a medium endures, and its value can be read with any positive chance at all,
then there is a delay beyond which reading it is more reliable than the
chance that *anyone* in the crew remembers. Assumes the two laws of media. -/
theorem enduring_beats_crew {S V : Type} [BEq V] (E : Medium S V) (hE : Endures E) (s : S) (v : V)
    (hr : 0 < E.pRead s v 0) (ms : List (Nat → Dist (Option V)))
    (hp : ∀ m ∈ ms, ∀ d, Proper (m d)) (hf : ∀ m ∈ ms, Fading m v) :
    ∃ D, ∀ d, D ≤ d → pAny (ms.map fun m => m d) v < E.pRead s v d := by
  obtain ⟨D, h⟩ := crew_fades v ms hp hf _ hr
  refine ⟨D, fun d hd => ?_⟩
  have : E.pRead s v d = E.pRead s v 0 := by
    simp only [Medium.pRead]; rw [hE, hE]
  rw [this]; exact h d hd

/-! ### Pilots -/

/-- A pilot, as far as remembering goes: an activation memory and the cue
used to probe it. -/
structure Pilot where
  params : ActParams
  memory : ActState
  cue : Item

/-- What the theory of memory requires of a pilot: similarity and failure
weights in range, and no use of memory in the future. -/
def Pilot.Ok (p : Pilot) : Prop :=
  0 ≤ p.params.mu ∧ p.params.mu ≤ 1 ∧ 0 < p.params.theta ∧ Past p.memory

/-- What the pilot recalls after an unrehearsed delay. -/
def Pilot.recall (p : Pilot) (d : Nat) : Dist (Option Item) :=
  retrieve p.params (idle d p.memory) p.cue

theorem proper_retrieve (P : ActParams) (hμ : 0 ≤ P.mu) (hθ : 0 < P.theta) (s : ActState) (x : Item) :
    Proper (retrieve P s x) := by
  refine ⟨nonneg_sample _ _ (weight_nonneg P hμ (by grind) s x), mass_sample _ _ ?_⟩
  have := theta_le_total P hμ hθ s x
  grind

/-- **Why the cockpit's memory must be outside the pilots.** Take any crew,
of any size and with any experience, and any device that holds the value and
is read correctly with any positive probability. There is a delay beyond
which the device is more reliable than the chance that any pilot recalls the
value. Postulates: activation memory with a positive failure weight.
Conditions: no rehearsal during the delay; pilots recall independently. -/
theorem device_beats_pilots (crew : List Pilot) (hc : ∀ p ∈ crew, p.Ok) (v : Item)
    (look : Item → Dist (Option Item)) (hr : 0 < prob (look v) (· == some v)) :
    ∃ D, ∀ d, D ≤ d →
      pAny (crew.map fun p => p.recall d) v < (device look).pRead (some v) v d := by
  have := enduring_beats_crew (device look) (device_endures look) (some v) v hr
    (crew.map Pilot.recall)
    (by
      intro m hm d
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      obtain ⟨h1, _, h3, _⟩ := hc p hp
      exact proper_retrieve _ h1 h3 _ _)
    (by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      obtain ⟨h1, h2, h3, h4⟩ := hc p hp
      exact recall_fades p.params h1 h2 h3 p.memory h4 p.cue v)
  simpa [List.map_map, Function.comp_def] using this

/-! ### Seeing the value again -/

/-- The weight on everything but `y` is at least the failure weight. -/
theorem theta_le_rest (P : ActParams) (hμ : 0 ≤ P.mu) (hθ : 0 < P.theta) (s : ActState) (x y : Item) :
    P.theta ≤ strengthIn (outcomes s) (weight P s x) (fun o => !(o == some y)) := by
  have := strengthIn_nonneg (s.chunks.map fun c => some c.code) (weight P s x)
    (fun o => !(o == some y)) (weight_nonneg P hμ (by grind) s x)
  simp only [outcomes, strengthIn] at this ⊢
  simp [weight] at this ⊢
  grind

theorem countOf_pos {s : ActState} {y : Item} (h : 0 < baseOf s y) : 1 ≤ countOf s y := by
  simp only [baseOf, countOf] at h ⊢
  cases hc : s.chunks.filter (fun c => c.code == y) with
  | nil => rw [hc] at h; simp at h
  | cons c cs => simp

theorem primeFactor_gt_one {s : ActState} {y : Item} {j : Nat} (hj : 1 ≤ j) (hB : 0 < baseOf s y) :
    1 < 1 + (countOf s y : Rat) * j / baseOf s y := by
  have h1 : (0 : Rat) < (countOf s y : Rat) := by
    have := cast_le (countOf_pos hB); simp at this; grind
  have h2 : (0 : Rat) < (j : Rat) := by have := cast_le hj; simp at this; grind
  have h3 := Rat.mul_pos (Rat.mul_pos h1 h2) (Rat.inv_pos.mpr hB)
  have e : (countOf s y : Rat) * j / baseOf s y = (countOf s y : Rat) * j * (baseOf s y)⁻¹ := by grind
  rw [e]; grind

/-- **Seeing a value restores it.** A value in memory that has just been seen
(on the card, on a bug, or heard) is more likely to be recalled than before,
for any cue that had any chance of recalling it. -/
theorem seeing_raises (P : ActParams) (hμ : 0 ≤ P.mu) (hθ : 0 < P.theta) (s : ActState)
    (h1 : 1 ≤ s.now) (x y : Item) (j : Nat) (hj : 1 ≤ j) (hB : 0 < baseOf s y)
    (hy : 0 < prob (retrieve P s x) (· == some y)) :
    prob (retrieve P s x) (· == some y) < prob (retrieve P (rehearse s y j) x) (· == some y) := by
  have hρ := primeFactor_gt_one hj hB
  rw [retrieve_rehearse P s y j h1 (by grind) x, prob_primed]
  have hR := theta_le_rest P hμ hθ s x y
  have hW0 := strengthIn_nonneg (outcomes s) (weight P s x) (· == some y)
    (weight_nonneg P hμ (by grind) s x)
  have hT : total (outcomes s) (weight P s x) =
      strengthIn (outcomes s) (weight P s x) (· == some y) +
        strengthIn (outcomes s) (weight P s x) (fun o => !(o == some y)) := by
    rw [total, strengthIn_split _ _ (fun _ => true) (· == some y)]; simp
  rw [prob_retrieve, hT] at hy ⊢
  generalize strengthIn (outcomes s) (weight P s x) (· == some y) = W at *
  generalize strengthIn (outcomes s) (weight P s x) (fun o => !(o == some y)) = R at *
  generalize 1 + (countOf s y : Rat) * j / baseOf s y = ρ at *
  have hW : 0 < W := by
    rcases Rat.le_iff_lt_or_eq.mp hW0 with h | h
    · exact h
    · rw [← h, Rat.div_def, Rat.zero_mul] at hy; exact absurd hy (by decide)
  have hRpos : 0 < R := by grind
  have hWρ : W < ρ * W := by
    have := Rat.mul_lt_mul_of_pos_right hρ hW; grind
  have k1 := Rat.mul_lt_mul_of_pos_right hWρ hRpos
  apply Phenomena.div_lt_div_cross (by grind) (by grind)
  grind

/-- **…at the expense of everything else.** The same event makes every other
value in memory less likely to be recalled. -/
theorem seeing_lowers_others (P : ActParams) (hμ : 0 ≤ P.mu) (hθ : 0 < P.theta) (s : ActState)
    (h1 : 1 ≤ s.now) (x y z : Item) (hzy : z ≠ y) (j : Nat) (hj : 1 ≤ j) (hB : 0 < baseOf s y)
    (hy : 0 < prob (retrieve P s x) (· == some y)) (hz : 0 < prob (retrieve P s x) (· == some z)) :
    prob (retrieve P (rehearse s y j) x) (· == some z) < prob (retrieve P s x) (· == some z) := by
  have hρ := primeFactor_gt_one hj hB
  rw [retrieve_rehearse P s y j h1 (by grind) x]
  have hR := theta_le_rest P hμ hθ s x y
  have hW0 := strengthIn_nonneg (outcomes s) (weight P s x) (· == some y)
    (weight_nonneg P hμ (by grind) s x)
  have hZ0 := strengthIn_nonneg (outcomes s) (weight P s x) (· == some z)
    (weight_nonneg P hμ (by grind) s x)
  have hT : total (outcomes s) (weight P s x) =
      strengthIn (outcomes s) (weight P s x) (· == some y) +
        strengthIn (outcomes s) (weight P s x) (fun o => !(o == some y)) := by
    rw [total, strengthIn_split _ _ (fun _ => true) (· == some y)]; simp
  have hT' : total (outcomes s) (weightIn P (primeOnly y (1 + (countOf s y : Rat) * j / baseOf s y)) s x) =
      (1 + (countOf s y : Rat) * j / baseOf s y) *
        strengthIn (outcomes s) (weight P s x) (· == some y) +
        strengthIn (outcomes s) (weight P s x) (fun o => !(o == some y)) := by
    obtain ⟨a, b⟩ := strengthIn_weightIn P s x y (1 + (countOf s y : Rat) * j / baseOf s y)
    rw [total, strengthIn_split _ _ (fun _ => true) (· == some y)]
    simp only [Bool.true_and]
    rw [a, b]
  have hzs : strengthIn (outcomes s)
      (weightIn P (primeOnly y (1 + (countOf s y : Rat) * j / baseOf s y)) s x) (· == some z) =
      strengthIn (outcomes s) (weight P s x) (· == some z) := by
    rw [strengthIn_eq_count, strengthIn_eq_count]
    simp [weightIn, primeOnly, hzy]
  simp only [retrieveIn, prob_sample]
  rw [hzs, hT']
  rw [prob_retrieve, hT] at hy hz ⊢
  generalize strengthIn (outcomes s) (weight P s x) (· == some y) = W at *
  generalize strengthIn (outcomes s) (weight P s x) (· == some z) = Z at *
  generalize strengthIn (outcomes s) (weight P s x) (fun o => !(o == some y)) = R at *
  generalize 1 + (countOf s y : Rat) * j / baseOf s y = ρ at *
  have hW : 0 < W := by
    rcases Rat.le_iff_lt_or_eq.mp hW0 with h | h
    · exact h
    · rw [← h, Rat.div_def, Rat.zero_mul] at hy; exact absurd hy (by decide)
  have hZ : 0 < Z := by
    rcases Rat.le_iff_lt_or_eq.mp hZ0 with h | h
    · exact h
    · rw [← h, Rat.div_def, Rat.zero_mul] at hz; exact absurd hz (by decide)
  have hWρ : W < ρ * W := by
    have := Rat.mul_lt_mul_of_pos_right hρ hW; grind
  apply Phenomena.div_lt_div_cross (by grind) (by grind)
  exact Rat.mul_lt_mul_of_pos_left (by grind) hZ

/-! ### An instance -/

/-- Two pilots who each studied the value once, among others, with failure
weight 1/10. -/
def twoPilots : List Pilot :=
  let P : ActParams := ⟨[0], 1 / 2, 1 / 10⟩
  let v := [true, false, false]
  [⟨P, study (study ⟨0, []⟩ [true, true, false]) v, v⟩, ⟨P, study ⟨0, []⟩ v, v⟩]

/-- **The bound is met early in an ordinary case.** A device misread one time
in ten is already more reliable than both pilots together after a delay of
10, though not at once. -/
theorem twoPilots_values :
    let v := [true, false, false]
    let look : Item → Dist (Option Item) := fun u => [(some u, 9 / 10), (none, 1 / 10)]
    (∀ p ∈ twoPilots, 0 ≤ p.params.mu ∧ p.params.mu ≤ 1 ∧ 0 < p.params.theta) ∧
      (device look).pRead (some v) v 0 < pAny (twoPilots.map fun p => p.recall 0) v ∧
      pAny (twoPilots.map fun p => p.recall 10) v < (device look).pRead (some v) v 10 := by
  decide +kernel

end Cog.Cockpit
