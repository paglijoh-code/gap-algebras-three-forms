import Threshold.Glue
import Threshold.Deriv
import Threshold.Kill
import Threshold.Setup
import Threshold.Block
import Threshold.Inj
import Threshold.Free
import Threshold.Presentation
import Threshold.Residual
import Threshold.Geometry
import Threshold.Main
import Threshold.Smooth
import Threshold.Tame
import Threshold.Zigzag
import Threshold.OneOutput

/-! Axiom check. Proved: `OpenRealization r` and `SmoothRealization r` for `3 ≤ r`, and the failure
of `SmoothRealization 1`. Two outputs are open here, so `MainTheorem` is only stated. -/

namespace Threshold

/-- info: 'Threshold.locIso_of_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms locIso_of_deriv
/-- info: 'Threshold.locIso_of_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms locIso_of_points
/-- info: 'Threshold.transfer_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transfer_of
/-- info: 'Threshold.openRealization_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms openRealization_of
/-- info: 'Threshold.setupExists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms setupExists
/-- info: 'Threshold.markOnto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms markOnto
/-- info: 'Threshold.frameDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frameDeriv
/-- info: 'Threshold.killZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms killZ
/-- info: 'Threshold.blockLemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blockLemma
/-- info: 'Threshold.frameInj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frameInj
/-- info: 'Threshold.locIso_of_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms locIso_of_maps
/-- info: 'Threshold.presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms presentation
/-- info: 'Threshold.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms residual
/-- info: 'Threshold.geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms geometry
/-- info: 'Threshold.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transfer
/-- info: 'Threshold.openRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms openRealization
/-- info: 'Threshold.OpenRealization.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OpenRealization.smooth
/-- info: 'Threshold.smoothRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms smoothRealization
/-- info: 'Threshold.Pointed.tame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pointed.tame_iff
/-- info: 'Threshold.law_tame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms law_tame
/-- info: 'Threshold.not_smoothRealization_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_smoothRealization_one

/-! The types are the named propositions. -/

example : BlockLemma → SetupExists := setupExists
example : MarkOnto := markOnto
example : FrameDeriv := frameDeriv
example : KillZ := killZ
example : BlockLemma := blockLemma
example : SetupExists := setupExists blockLemma
example : FrameInj := frameInj
example : Presentation := presentation
example : Residual := residual
example : ∀ r, 3 ≤ r → Geometry r := fun _ ↦ geometry
example : ∀ r, Transfer r := transfer
example : ∀ r, 3 ≤ r → OpenRealization r := fun _ ↦ openRealization
example : ∀ r, OpenRealization r → SmoothRealization r := fun _ ↦ OpenRealization.smooth
example : ∀ r, 3 ≤ r → SmoothRealization r := fun _ ↦ smoothRealization
example : ¬ SmoothRealization 1 := not_smoothRealization_one
example : ¬ OpenRealization 1 := fun h ↦ not_smoothRealization_one h.smooth

end Threshold
