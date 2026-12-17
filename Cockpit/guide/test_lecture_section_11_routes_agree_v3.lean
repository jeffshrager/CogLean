-- Tangled from test_lecture_section_11_routes_agree_v3.lit by weave.py. Edit that, not this.
import CogLib.Rep.Distribution
namespace Cog.Cockpit.Literate

def how_many_marks_are_above (reading : Nat) (marks : List Nat) : Nat :=
  marks.countP (fun mark => decide (reading < mark))

def call_by_memory (what_memory_returns : Nat → Nat)
    (speeds_on_card : List Nat) (airspeed : Nat) : Nat :=
  how_many_marks_are_above airspeed (speeds_on_card.map what_memory_returns)

def call_by_eye (what_the_eye_sees : Nat → Nat)
    (places_of_bugs : List Nat) (place_of_needle : Nat) : Nat :=
  how_many_marks_are_above
    (what_the_eye_sees place_of_needle) (places_of_bugs.map what_the_eye_sees)

def faster_is_further_along (place_on_dial : Nat → Nat) : Prop :=
  ∀ slower faster, slower < faster → (place_on_dial slower) < (place_on_dial faster)

theorem the_needle_tells_the_truth
    (place_on_dial : Nat → Nat)
    (h_the_dial_is_good : faster_is_further_along place_on_dial)
    (airspeed bug_speed : Nat) :
    (place_on_dial airspeed) < (place_on_dial bug_speed) ↔ airspeed < bug_speed := by
  rcases Nat.lt_trichotomy airspeed bug_speed with
    h_we_are_below_it | h_we_are_exactly_at_it | h_we_are_above_it
  · have the_needle_is_below_the_bug :=
      h_the_dial_is_good airspeed bug_speed h_we_are_below_it
    exact iff_of_true the_needle_is_below_the_bug h_we_are_below_it
  · rw [h_we_are_exactly_at_it]
    exact iff_of_false
      (Nat.lt_irrefl (place_on_dial bug_speed))
      (Nat.lt_irrefl bug_speed)
  · have the_needle_is_above_the_bug :=
      h_the_dial_is_good bug_speed airspeed h_we_are_above_it
    have the_needle_is_not_below_the_bug := Nat.lt_asymm the_needle_is_above_the_bug
    have we_are_not_below_it := Nat.lt_asymm h_we_are_above_it
    exact iff_of_false the_needle_is_not_below_the_bug we_are_not_below_it

theorem the_two_routes_agree
    (place_on_dial : Nat → Nat)
    (h_the_dial_is_good : faster_is_further_along place_on_dial)
    (what_the_eye_sees : Nat → Nat)
    (x_the_eye_is_perfect : ∀ place, (what_the_eye_sees place) = place)
    (what_memory_returns : Nat → Nat)
    (x_the_memory_is_perfect : ∀ speed, (what_memory_returns speed) = speed)
    (speeds_on_card : List Nat) (airspeed : Nat) :
    (call_by_eye what_the_eye_sees
        (speeds_on_card.map place_on_dial) (place_on_dial airspeed))
      = (call_by_memory what_memory_returns speeds_on_card airspeed) := by
  simp only [call_by_eye, call_by_memory, how_many_marks_are_above,
    x_the_eye_is_perfect, x_the_memory_is_perfect,
    List.countP_map, Function.comp_def,
    the_needle_tells_the_truth place_on_dial h_the_dial_is_good airspeed]

theorem the_dial_as_seen_is_good
    (place_on_dial : Nat → Nat)
    (h_the_dial_is_good : faster_is_further_along place_on_dial)
    (what_the_eye_sees : Nat → Nat)
    (x_the_eye_keeps_things_in_order :
      ∀ nearer further, nearer < further →
        (what_the_eye_sees nearer) < (what_the_eye_sees further)) :
    faster_is_further_along (fun speed => what_the_eye_sees (place_on_dial speed)) := by
  intro slower faster h_slower_is_slower
  have the_places_are_in_order :=
    h_the_dial_is_good slower faster h_slower_is_slower
  exact x_the_eye_keeps_things_in_order
    (place_on_dial slower) (place_on_dial faster) the_places_are_in_order

theorem the_eye_need_not_be_perfect
    (place_on_dial : Nat → Nat)
    (h_the_dial_is_good : faster_is_further_along place_on_dial)
    (what_the_eye_sees : Nat → Nat)
    (x_the_eye_keeps_things_in_order :
      ∀ nearer further, nearer < further →
        (what_the_eye_sees nearer) < (what_the_eye_sees further))
    (what_memory_returns : Nat → Nat)
    (x_the_memory_is_perfect : ∀ speed, (what_memory_returns speed) = speed)
    (speeds_on_card : List Nat) (airspeed : Nat) :
    (call_by_eye what_the_eye_sees
        (speeds_on_card.map place_on_dial) (place_on_dial airspeed))
      = (call_by_memory what_memory_returns speeds_on_card airspeed) := by
  have what_is_seen_tells_the_truth :=
    the_needle_tells_the_truth
      (fun speed => what_the_eye_sees (place_on_dial speed))
      (the_dial_as_seen_is_good place_on_dial h_the_dial_is_good
        what_the_eye_sees x_the_eye_keeps_things_in_order)
      airspeed
  simp only [call_by_eye, call_by_memory, how_many_marks_are_above,
    x_the_memory_is_perfect,
    List.countP_map, Function.comp_def,
    what_is_seen_tells_the_truth]

theorem memory_has_no_such_slack
    (what_memory_returns : Nat → Nat) (bug_speed : Nat)
    (h_memory_gets_it_wrong : (what_memory_returns bug_speed) ≠ bug_speed) :
    ∃ airspeed,
      (call_by_memory what_memory_returns [bug_speed] airspeed)
        ≠ (how_many_marks_are_above airspeed [bug_speed]) := by
  rcases Nat.lt_or_gt_of_ne h_memory_gets_it_wrong with
    h_remembered_too_low | h_remembered_too_high
  · exact ⟨what_memory_returns bug_speed, by
      simp [call_by_memory, how_many_marks_are_above, h_remembered_too_low]⟩
  · exact ⟨bug_speed, by
      simp [call_by_memory, how_many_marks_are_above, h_remembered_too_high]⟩

end Cog.Cockpit.Literate
