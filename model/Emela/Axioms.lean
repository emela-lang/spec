import Emela.Host

/-!
# The axioms the theorems depend on

Each theorem depends only on the three axioms of Lean's library. A proof left open (`sorry`) would
add `sorryAx` to the list, and the build would fail here.
-/

/-- info: 'Emela.sound_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.sound_program

/-- info: 'Emela.sound_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.sound_main

/-- info: 'Emela.not_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.not_reached

/-- info: 'Emela.no_io' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.no_io

/-- info: 'Emela.no_wait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.no_wait

/-- info: 'Emela.no_external' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.no_external

/-- info: 'Emela.pure_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.pure_silent

/-- info: 'Emela.main_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.main_inside

/-- info: 'Emela.fails_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.fails_sound

/-- info: 'Emela.no_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.no_fail

/-- info: 'Emela.interrupted_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.interrupted_waits

/-- info: 'Emela.call_place' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Emela.call_place

/-- info: 'Emela.open_place' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Emela.open_place
