import Planes.Main

/-! Axiom audit: only `propext`, `Classical.choice` and `Quot.sound` may appear. -/

/-- info: 'Planes.notie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planes.notie

/-- info: 'Planes.index_of_equal_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planes.index_of_equal_height

/-- info: 'Planes.height_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planes.height_ne_zero

/-- info: 'Planes.critical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planes.critical_iff

/-- info: 'Planes.hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planes.hessian
