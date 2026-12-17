-- Tangled from test_lecture_section_11_routes_agree_v2.lit by weave.py. Edit that, not this.
import CogLib.Rep.Distribution
namespace Cog.Cockpit.Literate

def how_many_marks_are_above (reading : Nat) (marks : List Nat) : Nat :=
  marks.countP fun mark => decide (reading < mark)

def call_by_memory (remembered_speeds : List Nat) (airspeed : Nat) : Nat :=
  how_many_marks_are_above airspeed remembered_speeds

def call_by_eye (places_of_bugs : List Nat) (place_of_needle : Nat) : Nat :=
  how_many_marks_are_above place_of_needle places_of_bugs

def faster_is_further_along (place_on_dial : Nat → Nat) : Prop :=
  ∀ slower faster, slower < faster → place_on_dial slower < place_on_dial faster

theorem the_needle_tells_the_truth
    (place_on_dial : Nat → Nat)
    (h_the_dial_is_good : faster_is_further_along place_on_dial)
    (airspeed bug_speed : Nat) :
    place_on_dial airspeed < place_on_dial bug_speed ↔ airspeed < bug_speed := by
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
    (speeds_on_card : List Nat) (airspeed : Nat) :
    call_by_eye (speeds_on_card.map place_on_dial) (place_on_dial airspeed)
      = call_by_memory speeds_on_card airspeed := by
  simp only [call_by_eye, call_by_memory, how_many_marks_are_above,
    List.countP_map, Function.comp_def,
    the_needle_tells_the_truth place_on_dial h_the_dial_is_good airspeed]

end Cog.Cockpit.Literate
