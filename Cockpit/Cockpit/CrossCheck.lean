/-
Cross-checks: when two pilots are better than one, and when they aren't.

The pilot not flying picks the speed card that matches the airplane's
weight. Each pilot then sets the bugs on their own airspeed dial. The
checklist has both compare their bugs with the other's and with the card
(Hutchins 1995, p. 274); the card's printed weight can also be compared with
the fuel quantity indicator (p. 276).

What a comparison can catch depends on the paths by which the two things
compared got their values. A check between two copies catches what went wrong
after their paths parted, and nothing from before.

Postulates: the paths below. Conditions: given its source, each copy is made
independently; slips have the stated chances. Where slips come from is in
`Cockpit/Slips`.

* `agreeing_error_le`: two bugs set separately from the posted card are both
  wrong and alike with chance at most `ε₁ ε₂`.
* `shared_source_blind`: a wrong card, faithfully copied, passes every check
  of bugs against bugs and card.
* `crosscheck_floor`: so undetected error can't go below the chance of a
  wrong card, times the chance of faithful copying.
* `upstream_check`: comparing the card's weight with the indicator's removes
  that floor. `indicator_blind`: unless the indicator itself is wrong.
* `spoken_route_couples`, `posted_beats_spoken`: if one pilot sets the bugs
  from what the other says, both dials show the same misreading. Posting the
  card gives the information a second path (p. 276).
-/

import CogLib.Rep.Distribution
import Cockpit.Delay

namespace Cog.Cockpit

open Dist

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-! ### Probability -/

theorem prob_mono {α : Type} (d : Dist α) (e g : α → Bool) (hd : Nonneg d)
    (h : ∀ a, e a = true → g a = true) : prob d e ≤ prob d g := by
  rw [prob_split d g e]
  have e1 : prob d (fun a => g a && e a) = prob d e := by
    apply prob_congr; intro a
    cases he : e a
    · simp
    · simp [h a he]
  have := prob_nonneg d (fun a => g a && !e a) hd
  rw [e1]; grind

/-- If, after every first-stage outcome in `g`, the event has chance at least
`q`, it has chance at least `g`'s share times `q`. -/
theorem prob_bind_ge {α β : Type} (d : Dist α) (f : α → Dist β) (e : β → Bool) (g : α → Bool) (q : Rat)
    (hd : Nonneg d) (hf : ∀ a, Nonneg (f a)) (hq : ∀ a, g a = true → q ≤ prob (f a) e) :
    prob d g * q ≤ prob (Dist.bind d f) e := by
  induction d with
  | nil => simp [prob, Dist.bind]
  | cons x d ih =>
    obtain ⟨a, p⟩ := x
    have hp : 0 ≤ p := hd _ List.mem_cons_self
    have ih := ih fun y hy => hd y (List.mem_cons_of_mem _ hy)
    rw [prob_bind_cons]
    simp only [prob]
    by_cases h : g a = true
    · have := Rat.mul_le_mul_of_nonneg_left (hq a h) hp
      simp only [h, ite_true]; grind
    · have := Rat.mul_nonneg hp (prob_nonneg (f a) e (hf a))
      simp only [h]; grind

/-- If, after every first-stage outcome, the event has chance at most `q`, it
has chance at most `q`. -/
theorem prob_bind_le {α β : Type} (d : Dist α) (f : α → Dist β) (e : β → Bool) (q : Rat)
    (hd : Proper d) (hq : ∀ a, prob (f a) e ≤ q) : prob (Dist.bind d f) e ≤ q := by
  obtain ⟨hn, hm⟩ := hd
  have : ∀ d : Dist α, Nonneg d → prob (Dist.bind d f) e ≤ mass d * q := by
    intro d
    induction d with
    | nil => intro _; simp [prob, Dist.bind, mass]
    | cons x d ih =>
      intro hd
      obtain ⟨a, p⟩ := x
      have hp : 0 ≤ p := hd _ List.mem_cons_self
      have ih := ih fun y hy => hd y (List.mem_cons_of_mem _ hy)
      have := Rat.mul_le_mul_of_nonneg_left (hq a) hp
      rw [prob_bind_cons]
      simp only [mass, prob, ite_true] at ih ⊢
      grind
  have := this d hn
  rw [hm] at this; grind

/-! ### Two ways to set two dials -/

/-- Making a copy of a value: reading it and setting it, or hearing it. -/
abbrev Copy (V : Type) := V → Dist V

/-- **The posted card**: each pilot sets a dial from the card. -/
def fromCard (pnf pf : Copy V) (c : V) : Dist (V × V) :=
  Dist.bind (pnf c) fun a => Dist.bind (pf c) fun b => Dist.pure (a, b)

/-- **The spoken route**: the pilot not flying reads the card, sets a dial
and says the value; the pilot flying sets a dial from what they hear. -/
def fromSpeech (pnf hear : Copy V) (c : V) : Dist (V × V) :=
  Dist.bind (pnf c) fun a => Dist.bind (hear a) fun b => Dist.pure (a, b)

/-- The dials agree: the bug-to-bug check passes. -/
def agree (p : V × V) : Bool := p.1 == p.2

/-- The dials agree on a value other than `c`: a slip that the bug-to-bug
check does not catch. -/
def agreeOnWrong (c : V) (p : V × V) : Bool := !(p.1 == c) && agree p

/-- The chance of a slip in copying `c`. -/
def slip (k : Copy V) (c : V) : Rat := prob (k c) fun a => !(a == c)

omit [DecidableEq V] in
theorem prob_fromCard (pnf pf : Copy V) (c : V) (e g : V → Bool) :
    prob (fromCard pnf pf c) (fun p => e p.1 && g p.2) = prob (pnf c) e * prob (pf c) g := by
  unfold fromCard
  have h : ∀ a, prob (Dist.bind (pf c) fun b => Dist.pure (a, b)) (fun p => e p.1 && g p.2) =
      if e a then prob (pf c) g else 0 := by
    intro a
    rw [prob_bind_pure]
    cases he : e a
    · simp [he, prob_false]
    · simp [he]
  rw [prob_bind_ite _ _ _ e _ _ h]
  grind

omit [DecidableEq V] in
theorem nonneg_fromCard (pnf pf : Copy V) (c : V) (h1 : Nonneg (pnf c)) (h2 : Nonneg (pf c)) :
    Nonneg (fromCard pnf pf c) :=
  nonneg_bind _ _ h1 fun _ => nonneg_bind _ _ h2 fun _ => nonneg_pure _

/-- **Separate copies multiply.** If both pilots set their bugs from the
posted card, the chance that both are wrong and agree, so that comparing the
dials reveals nothing, is at most the product of their chances of a slip.
Condition: given the card, the pilots slip independently. -/
theorem agreeing_error_le (pnf pf : Copy V) (c : V) (h1 : Nonneg (pnf c)) (h2 : Nonneg (pf c)) :
    prob (fromCard pnf pf c) (agreeOnWrong c) ≤ slip pnf c * slip pf c := by
  have := prob_mono (fromCard pnf pf c) (agreeOnWrong c)
    (fun p => (!(p.1 == c)) && (!(p.2 == c))) (nonneg_fromCard _ _ _ h1 h2) (by
      intro p hp
      simp only [agreeOnWrong, agree, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
        beq_iff_eq] at hp ⊢
      exact ⟨hp.1, hp.2 ▸ hp.1⟩)
  have e := prob_fromCard pnf pf c (fun a => !(a == c)) (fun a => !(a == c))
  simp only [slip]; rw [← e]; exact this

/-- **The spoken route couples the pilots.** If the pilot flying sets the
bugs from what they hear, heard correctly with chance at least `q`, then the
two dials agree on a wrong value with chance at least the reader's whole
chance of a slip, times `q`. The second pilot adds a dial, not a check. -/
theorem spoken_route_couples (pnf hear : Copy V) (c : V) (q : Rat) (h1 : Nonneg (pnf c))
    (h2 : ∀ a, Nonneg (hear a)) (hq : ∀ a, q ≤ prob (hear a) (· == a)) :
    slip pnf c * q ≤ prob (fromSpeech pnf hear c) (agreeOnWrong c) := by
  apply prob_bind_ge _ _ _ _ _ h1 (fun a => nonneg_bind _ _ (h2 a) fun _ => nonneg_pure _)
  intro a ha
  rw [prob_bind_pure]
  have : prob (hear a) (fun b => agreeOnWrong c (a, b)) = prob (hear a) (· == a) := by
    apply prob_congr; intro b
    simp only [agreeOnWrong, agree, ha, Bool.true_and]
    exact Bool.beq_comm
  rw [this]; exact hq a

/-- **Posting the card beats reading it aloud.** With the same reader, who
sometimes slips, undetected agreement on a wrong value is less likely when
the second pilot also works from the card, provided that pilot misreads the
card less often than they hear correctly. The card is a second path for the
information (Hutchins, p. 276). -/
theorem posted_beats_spoken (pnf pf hear : Copy V) (c : V) (q : Rat) (h1 : Nonneg (pnf c))
    (hpf : Nonneg (pf c)) (h2 : ∀ a, Nonneg (hear a)) (hq : ∀ a, q ≤ prob (hear a) (· == a))
    (hslip : 0 < slip pnf c) (hlt : slip pf c < q) :
    prob (fromCard pnf pf c) (agreeOnWrong c) < prob (fromSpeech pnf hear c) (agreeOnWrong c) := by
  have a := agreeing_error_le pnf pf c h1 hpf
  have b := spoken_route_couples pnf hear c q h1 h2 hq
  have := Rat.mul_lt_mul_of_pos_left hlt hslip
  grind

/-- **Readback checks the hearing, not the reading.** If speech is heard
correctly, the value read back always matches the value said, whatever the
card says. -/
theorem readback_blind (pnf : Copy V) (c : V) (h : mass (pnf c) = 1) :
    prob (fromSpeech pnf Dist.pure c) agree = 1 := by
  unfold fromSpeech
  simp only [bind_pure_left]
  rw [prob_bind_pure]
  have : prob (pnf c) (fun a => agree (a, a)) = mass (pnf c) := by
    apply prob_congr; intro a; simp [agree]
  rw [this, h]

/-! ### The whole procedure: choosing the card, then setting the bugs -/

/-- Choose a card (from `select`), then set both dials from it. `speeds c` is
what card `c` says. -/
def approach (select : Dist W) (speeds : W → V) (pnf pf : Copy V) : Dist (W × V × V) :=
  Dist.bind select fun c => Dist.bind (fromCard pnf pf (speeds c)) fun p => Dist.pure (c, p)

/-- The checklist's checks: bug against bug, and each against the card. -/
def bugChecks (speeds : W → V) (o : W × V × V) : Bool :=
  agree o.2 && (o.2.1 == speeds o.1) && (o.2.2 == speeds o.1)

/-- The card's printed weight against the indicated weight. -/
def weightCheck (indicated : W) (o : W × V × V) : Bool := o.1 == indicated

/-- The dial is set wrong, for an airplane of weight `w`. -/
def wrongFor (speeds : W → V) (w : W) (o : W × V × V) : Bool := !(o.2.1 == speeds w)

/-- The chance of choosing a card whose speeds are wrong for `w`. -/
def wrongCard (select : Dist W) (speeds : W → V) (w : W) : Rat :=
  prob select fun c => !(speeds c == speeds w)

omit [DecidableEq W] in
/-- **A shared source is invisible to checks downstream of it.** Whatever card
was chosen, if both pilots copy it faithfully, the bug-to-bug and bug-to-card
checks pass for certain, and the dials are wrong exactly as often as the card
is. -/
theorem shared_source_blind (select : Dist W) (speeds : W → V) (w : W) (h : mass select = 1) :
    prob (approach select speeds Dist.pure Dist.pure) (bugChecks speeds) = 1 ∧
      prob (approach select speeds Dist.pure Dist.pure) (wrongFor speeds w) =
        wrongCard select speeds w := by
  have e : approach select speeds Dist.pure Dist.pure =
      Dist.bind select fun c => Dist.pure (c, speeds c, speeds c) := by
    simp only [approach, fromCard, bind_pure_left]
  rw [e, prob_bind_pure, prob_bind_pure]
  refine ⟨?_, rfl⟩
  have : prob select (fun c => bugChecks speeds (c, speeds c, speeds c)) = mass select := by
    apply prob_congr; intro c; simp [bugChecks, agree]
  rw [this, h]

omit [DecidableEq W] in
/-- **The floor under cross-checking.** If the wrong card is chosen with
chance `α`, and each pilot copies faithfully with chances at least `q₁` and
`q₂`, then the dials are wrong *and pass every check against each other and
the card* with chance at least `α q₁ q₂`. The more careful the copying, the
closer this bound is to `α`. -/
theorem crosscheck_floor (select : Dist W) (speeds : W → V) (w : W) (pnf pf : Copy V) (q₁ q₂ : Rat)
    (hs : Nonneg select) (h1 : ∀ v, Nonneg (pnf v)) (h2 : ∀ v, Nonneg (pf v)) (hq : 0 ≤ q₂)
    (g1 : ∀ v, q₁ ≤ prob (pnf v) (· == v)) (g2 : ∀ v, q₂ ≤ prob (pf v) (· == v)) :
    wrongCard select speeds w * (q₁ * q₂) ≤
      prob (approach select speeds pnf pf) (fun o => wrongFor speeds w o && bugChecks speeds o) := by
  apply prob_bind_ge _ _ _ _ _ hs
    (fun c => nonneg_bind _ _ (nonneg_fromCard _ _ _ (h1 _) (h2 _)) fun _ => nonneg_pure _)
  intro c hc
  rw [prob_bind_pure]
  have e := prob_fromCard pnf pf (speeds c) (· == speeds c) (· == speeds c)
  have : prob (fromCard pnf pf (speeds c)) (fun p => p.1 == speeds c && p.2 == speeds c) ≤
      prob (fromCard pnf pf (speeds c))
        (fun p => wrongFor speeds w (c, p) && bugChecks speeds (c, p)) := by
    apply prob_mono _ _ _ (nonneg_fromCard _ _ _ (h1 _) (h2 _))
    intro p hp
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hp hc
    simp [wrongFor, bugChecks, agree, hp.1, hp.2, hc]
  rw [e] at this
  have a1 := Rat.mul_le_mul_of_nonneg_right (g1 (speeds c)) hq
  have p0 := prob_nonneg (pnf (speeds c)) (· == speeds c) (h1 _)
  have a2 := Rat.mul_le_mul_of_nonneg_left (g2 (speeds c)) p0
  grind

/-- **A check against something upstream removes the floor.** If the card's
weight is compared with a correct indicator, and the dials with each other,
then a wrong setting passes both with chance at most `ε²`, however often the
wrong card is chosen. Conditions: the indicator is right, the check is done,
and the pilots slip independently, each with chance at most `ε`. -/
theorem upstream_check (select : Dist W) (speeds : W → V) (w : W) (pnf pf : Copy V) (ε : Rat)
    (hs : Proper select) (h1 : ∀ v, Nonneg (pnf v)) (h2 : ∀ v, Nonneg (pf v))
    (g1 : ∀ v, slip pnf v ≤ ε) (g2 : ∀ v, slip pf v ≤ ε) :
    prob (approach select speeds pnf pf)
      (fun o => wrongFor speeds w o && agree o.2 && weightCheck w o) ≤ ε * ε := by
  have s1 : ∀ v, 0 ≤ slip pnf v := fun v => prob_nonneg _ _ (h1 v)
  have s2 : ∀ v, 0 ≤ slip pf v := fun v => prob_nonneg _ _ (h2 v)
  apply prob_bind_le _ _ _ _ hs
  intro c
  rw [prob_bind_pure]
  by_cases hc : c = w
  · subst hc
    have e : prob (fromCard pnf pf (speeds c))
        (fun p => wrongFor speeds c (c, p) && agree p && weightCheck c (c, p)) =
        prob (fromCard pnf pf (speeds c)) (agreeOnWrong (speeds c)) := by
      apply prob_congr; intro p; simp [wrongFor, weightCheck, agreeOnWrong]
    rw [e]
    have a := agreeing_error_le pnf pf (speeds c) (h1 _) (h2 _)
    have b := Rat.mul_le_mul_of_nonneg_right (g1 (speeds c)) (s2 (speeds c))
    have hε : 0 ≤ ε := Rat.le_trans (s1 (speeds c)) (g1 (speeds c))
    have d := Rat.mul_le_mul_of_nonneg_left (g2 (speeds c)) hε
    grind
  · have e : prob (fromCard pnf pf (speeds c))
        (fun p => wrongFor speeds w (c, p) && agree p && weightCheck w (c, p)) = 0 := by
      rw [← prob_false (fromCard pnf pf (speeds c))]
      apply prob_congr; intro p; simp [weightCheck, hc]
    rw [e]
    have hε : 0 ≤ ε := Rat.le_trans (s1 (speeds c)) (g1 (speeds c))
    exact Rat.mul_nonneg hε hε

/-- **…and is blind in turn to what is upstream of it.** If the indicator
itself is wrong, and the card is chosen to match it, every check passes and
the dials are wrong. -/
theorem indicator_blind (speeds : W → V) (w indicated : W) (h : speeds indicated ≠ speeds w) :
    prob (approach (Dist.pure indicated) speeds Dist.pure Dist.pure)
      (fun o => wrongFor speeds w o && bugChecks speeds o && weightCheck indicated o) = 1 := by
  simp only [approach, fromCard, bind_pure_left, prob_pure]
  simp [wrongFor, bugChecks, agree, weightCheck, h]

/-! ### An instance -/

/-- Four possible values; a slip lands on each of the other three alike. -/
def slipTo (ε : Rat) : Copy (Fin 4) := fun c =>
  [0, 1, 2, 3].map fun v => (v, if v = c then 1 - ε else ε / 3)

/-- **Numbers for the bounds.** The wrong card one time in a hundred, slips
one time in ten. Undetected error: about 1 in 88 with the card posted and
the bugs compared, 9 in 100 by the spoken route (with the right card),
and 1 in 303 once the weight is checked too. -/
theorem crosscheck_values :
    let select : Dist (Fin 4) := slipTo (1 / 100) 0
    let k := slipTo (1 / 10)
    (∀ v : Fin 4, slip k v = 1 / 10) ∧
      prob (approach select id k k) (fun o => wrongFor id 0 o && agree o.2) < 1 / 87 ∧
      prob (fromSpeech k k (0 : Fin 4)) (agreeOnWrong 0) = 9 / 100 ∧
      prob (approach select id k k) (fun o => wrongFor id 0 o && agree o.2 && weightCheck 0 o) =
        33 / 10000 := by
  decide +kernel

end Cog.Cockpit
