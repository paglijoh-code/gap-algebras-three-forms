import Threshold.Glue
import Threshold.Block
import Threshold.Setup
import Threshold.Deriv
import Threshold.Residual
import Threshold.Inj
import Threshold.Presentation
import Threshold.Geometry

/-! Three or more outputs realize every pointed affine scheme of finite type over `ℚ`,
up to an affine space. This is (i) ⇒ (ii) of Theorem 1.1. (iii) is in `Smooth` and the failure
for one output in `OneOutput`. The failure for two outputs is not proved, so the full theorem,
`MainTheorem`, is only stated. -/

namespace Threshold

/-- The transfer theorem. -/
theorem transfer (r : ℕ) : Transfer r :=
  transfer_of (setupExists blockLemma) markOnto frameDeriv residual frameInj r

/-- Theorem 1.1, (i) ⇒ (ii). -/
theorem openRealization {r : ℕ} (hr : 3 ≤ r) : OpenRealization r :=
  openRealization_of hr presentation (geometry hr) (transfer r)

end Threshold
