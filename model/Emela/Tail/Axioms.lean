import Emela.Tail.Bind
import Emela.Tail.Generated
import Emela.Tail.Grow
import Emela.Tail.Impl
import Emela.Tail.Tests

/-!
# Tail calls: the axioms the theorems depend on

As in `Emela/Axioms.lean`: a proof left open would add `sorryAx`, and the build would fail here.
-/

/-- info: 'Emela.Tail.jump_iff_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.jump_iff_tail

/-- info: 'Emela.Tail.w3102_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.w3102_iff

/-- info: 'Emela.Tail.one_of_three' depends on axioms: [propext] -/
#guard_msgs in #print axioms Emela.Tail.one_of_three

/-- info: 'Emela.Tail.label_innermost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.label_innermost

/-- info: 'Emela.Tail.innermost_unique' does not depend on any axioms -/
#guard_msgs in #print axioms Emela.Tail.innermost_unique

/-- info: 'Emela.Tail.reenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.reenter

/-- info: 'Emela.Tail.depth_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.depth_bound

/-- info: 'Emela.Tail.only_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.only_tail_bound

/-- info: 'Emela.Tail.frame_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.frame_stays

/-- info: 'Emela.Tail.same_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.same_meaning

/-- info: 'Emela.Tail.mark_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.mark_same

/-- info: 'Emela.Tail.bind_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.bind_same

/-- info: 'Emela.Tail.bind_works' depends on axioms: [propext] -/
#guard_msgs in #print axioms Emela.Tail.bind_works

/-- info: 'Emela.Tail.Tests.turns_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.Tests.turns_all

/-- info: 'Emela.Tail.Tests.count_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.Tests.count_grows

/-- info: 'Emela.Tail.Tests.walk_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.Tests.walk_grows

/-- info: 'Emela.Tail.Tests.walkR_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.Tests.walkR_grows

/-- info: 'Emela.Tail.Tests.walk_elided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.Tests.walk_elided

/-- info: 'Emela.Tail.Impl.node_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.Impl.node_bound

/-- info: 'Emela.Tail.Impl.self_op_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms Emela.Tail.Impl.self_op_same

/-- info: 'Emela.Tail.Impl.choice_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Emela.Tail.Impl.choice_same
