/-
Slips: one source of error in setting the bugs, derived from memory.

A pilot reads speeds from the card, holds them in memory, and slides the
bugs to them. Hutchins (1995, pp. 280-281) notes that the pilot may read
several speeds and then set them, or interleave reading and setting, and that
the demands on memory depend on which. Here both strategies run on CogLib's
activation memory.

This is an instance: the MD-80 card of Fig. 1, one choice of parameters. The
prototype (`analysis/cockpit_check.py`) finds the same order at all 330
parameter settings it tries, but no general theorem is proved.
-/

import Cockpit.Delay
import Cockpit.SpeedTask

namespace Cog.Cockpit

open Dist Cog.Act

/-- The low `k` bits of `n`. -/
def toBits (k n : Nat) : Item := (List.range k).map fun i => n.testBit i

/-- Which bug, and its speed, as one item in memory. -/
def bugItem (i speed : Nat) : Item := toBits 2 i ++ toBits 8 speed

/-- The four bugs of the 122,000 lb card. -/
def bugItems : List (Nat × Item) := card122.zipIdx.map fun (v, i) => (i, bugItem i v)

/-- The chance of recalling bug `i`'s own speed, cued by which bug it is. -/
def pSet (P : ActParams) (s : ActState) (b : Nat × Item) : Rat :=
  prob (retrieve P s (toBits 2 b.1)) (· == some b.2)

/-- The product of a list. -/
def prod (xs : List Rat) : Rat := xs.foldl (· * ·) 1

/-- **Hold all**: read the four speeds, then set the four bugs, one step
each. The chance that all are set right. -/
def holdAll (P : ActParams) : Rat :=
  let s := bugItems.foldl (fun s b => study s b.2) ⟨0, []⟩
  prod (bugItems.zipIdx.map fun (b, i) => pSet P (idle i s) b)

/-- **One at a time**: read a speed, set that bug, go on to the next. The
chance that all are set right. -/
def oneAtATime (P : ActParams) : Rat :=
  (bugItems.foldl (fun (acc : Rat × ActState) b =>
    let s := study acc.2 b.2
    (acc.1 * pSet P s b, idle 1 s)) (1, ⟨0, []⟩)).1

/-- **Interleaving reading and setting is safer** on the MD-80 card: all four
bugs are set right about half the time, against one time in twenty when all
four speeds are held at once. (Failure weight 1/10, a quarter of the weight
per mismatch on which bug it is. The absolute values mean little, since the
parameters are not fitted; the order is the result.) Both delay and
competition count against holding all. -/
theorem interleaving_safer :
    let P : ActParams := ⟨[0, 1], 1 / 4, 1 / 10⟩
    holdAll P < 6 / 100 ∧ 1 / 2 < oneAtATime P := by
  decide +kernel

end Cog.Cockpit
