module

public import Bost.KK.Bott11.Plane.DiracCross

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Topology FourierTransform SchwartzMap
open MeasureTheory Filter ContinuousLinearMap Bost.KK.BottDirac

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

theorem diracR_square :
    diracR 1 zero_lt_one * diracR 1 zero_lt_one =
      diracQ 1 zero_lt_one - diracQ 1 zero_lt_one * diracQ 1 zero_lt_one := by
  refine ContinuousLinearMap.ext fun y => PiLp.ext fun i => ?_
  change diracR 1 zero_lt_one (diracR 1 zero_lt_one y) i =
    (diracQ 1 zero_lt_one y - diracQ 1 zero_lt_one (diracQ 1 zero_lt_one y)) i
  rw [PiLp.sub_apply, diracQ_apply, diracQ_apply, diracQ_apply]
  fin_cases i
  · change diracR 1 zero_lt_one (diracR 1 zero_lt_one y) 0 = _
    rw [diracR_apply_zero, diracR_apply_one]
    exact congrArg (fun T : Op ℝ => T (y 0)) upperRes_lowerRes
  · change diracR 1 zero_lt_one (diracR 1 zero_lt_one y) 1 = _
    rw [diracR_apply_one, diracR_apply_zero]
    exact congrArg (fun T : Op ℝ => T (y 1)) lowerRes_upperRes

end Bost.KK.Bott11.Plane
