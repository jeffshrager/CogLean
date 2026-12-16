/-
The speed task: when to change the wing's configuration.

As the airplane slows, each configuration of slats and flaps has a minimum
maneuvering speed. The speeds are printed on a card chosen by gross weight
(Hutchins 1995, Fig. 1), and marked on the airspeed dial by sliding "speed
bugs" to them (Fig. 3). The pilot flying calls for the next configuration as
the needle nears a bug.

Two routes to the call (pp. 281-283):
* by numbers: recall the speeds, read the dial's scale, compare;
* by position: see which region of the dial, as divided by the bugs, the
  needle is in.

* `routes_agree`: the two give the same call at every airspeed, on any dial
  whose position increases with speed. This is why the second can replace the
  first.
* `misrecall_wrong_call`: one misremembered number gives a wrong call at some
  airspeed.
* `salmon_bug`: the bug's own width answers "within 5 knots?" (p. 283).
-/

import CogLib.Rep.Distribution

namespace Cog.Cockpit

/-- The region a value is in: how many of the marks it is below. On the
approach, this is how many configuration changes are due. -/
def region (marks : List Nat) (v : Nat) : Nat := marks.countP fun m => decide (v < m)

/-- The call by numbers: the remembered speeds against the airspeed read off
the scale. -/
def callByNumbers (remembered : List Nat) (airspeed : Nat) : Nat := region remembered airspeed

/-- The call by position: the bugs' places on the dial against the needle's.
`pos` is the dial, from speed to position. The pilot reads no number. -/
def callByPosition (bugs : List Nat) (needle : Nat) : Nat := region bugs needle

/-- A dial: position increases with speed. -/
def Increasing (pos : Nat → Nat) : Prop := ∀ u v, u < v → pos u < pos v

/-- **The two routes agree.** With the bugs set at the card's speeds, seeing
which region the needle is in gives the call that recalling the speeds and
comparing numbers would give, at every airspeed and on every increasing
dial. The task changes; its result does not. -/
theorem routes_agree (pos : Nat → Nat) (hpos : Increasing pos) (card : List Nat) (airspeed : Nat) :
    callByPosition (card.map pos) (pos airspeed) = callByNumbers card airspeed := by
  have key : ∀ m, decide (pos airspeed < pos m) = decide (airspeed < m) := by
    intro m
    by_cases h : airspeed < m
    · simp [h, hpos _ _ h]
    · rcases Nat.lt_or_ge m airspeed with h' | h'
      · have := hpos _ _ h'
        simp [h]; omega
      · have : airspeed = m := by omega
        subst this; simp
  simp only [callByPosition, callByNumbers, region, List.countP_map]
  congr 1
  funext m
  exact key m

/-- **A misremembered number gives a wrong call** at some airspeed. So the
route by numbers is only as good as recall of the numbers. -/
theorem misrecall_wrong_call (pre post : List Nat) (m m' : Nat) (h : m ≠ m') :
    ∃ v, callByNumbers (pre ++ m' :: post) v ≠ callByNumbers (pre ++ m :: post) v := by
  refine ⟨min m m', ?_⟩
  simp only [callByNumbers, region, List.countP_append, List.countP_cons]
  rcases Nat.lt_or_ge m m' with h' | h'
  · have e : min m m' = m := by omega
    simp [e, h']
  · have e : min m m' = m' := by omega
    simp [e, show m' < m by omega]

/-- **The salmon bug as a yardstick.** Near the approach speed the scale is
even: `k` units of position per knot. A bug centred on the target and ten
knots wide covers the needle exactly when the airspeed is within 5 knots of
the target. Close to its definitions; what it shows is that no arithmetic on
speeds is needed. -/
theorem salmon_bug (a k : Int) (hk : 0 < k) (target v : Int) :
    (a + k * target - 5 * k ≤ a + k * v ∧ a + k * v ≤ a + k * target + 5 * k) ↔
      (target - 5 ≤ v ∧ v ≤ target + 5) := by
  have e1 : a + k * target - 5 * k = a + k * (target - 5) := by
    rw [Int.mul_sub, Int.mul_comm 5 k]; omega
  have e2 : a + k * target + 5 * k = a + k * (target + 5) := by
    rw [Int.mul_add, Int.mul_comm 5 k]; omega
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Int.le_of_mul_le_mul_left (by omega : k * (target - 5) ≤ k * v) hk,
      Int.le_of_mul_le_mul_left (by omega : k * v ≤ k * (target + 5)) hk⟩
  · rintro ⟨h1, h2⟩
    have := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hk)
    have := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hk)
    omega

/-! ### The MD-80 card -/

/-- The four speeds bugged from the 122,000 lb card: clean, slats, 15° of
flaps, and the landing reference speed (p. 272). -/
def card122 : List Nat := [227, 177, 152, 128]

/-- At the 245 knots of Fig. 3 nothing is due; at 170, two changes are. -/
theorem card122_calls : callByNumbers card122 245 = 0 ∧ callByNumbers card122 170 = 2 := by decide

end Cog.Cockpit
