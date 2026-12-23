module

public import Bost.KK.Bott11.Plane.DiracFamily

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Topology FourierTransform SchwartzMap
open MeasureTheory Filter ContinuousLinearMap Bost.KK.BottDirac

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

theorem diracQ_resolvent (t : ℝ) :
    diracQ 1 zero_lt_one * (1 - (t ^ 2) • diracQ (lam t) (lam_pos t)) =
      diracQ (lam t) (lam_pos t) := by
  refine ContinuousLinearMap.ext fun y => PiLp.ext fun i => ?_
  change diracQ 1 zero_lt_one (y - (t ^ 2) • diracQ (lam t) (lam_pos t) y) i =
    diracQ (lam t) (lam_pos t) y i
  rw [diracQ_apply, PiLp.sub_apply, PiLp.smul_apply, diracQ_apply]
  exact congrArg (fun T : Op ℝ => T (y i)) (qCoord_resolvent t)

theorem lowerRes_resolvent (t : ℝ) :
    lowerRes 1 zero_lt_one * (1 - (t ^ 2) • qCoord ℝ (lam t) (lam_pos t)) =
      lowerRes (lam t) (lam_pos t) := by
  have h (j : Fin 2) (z : EucL2 ℝ) :
      rCoord ℝ 1 zero_lt_one j (z - (t ^ 2) • qCoord ℝ (lam t) (lam_pos t) z) =
        rCoord ℝ (lam t) (lam_pos t) j z := DFunLike.congr_fun (rCoord_resolvent t j) z
  refine ContinuousLinearMap.ext fun x => ?_
  change rCoord ℝ 1 zero_lt_one 0 (x - (t ^ 2) • qCoord ℝ (lam t) (lam_pos t) x) +
      rCoord ℝ 1 zero_lt_one 1 (reflect ℝ (x - (t ^ 2) • qCoord ℝ (lam t) (lam_pos t) x)) =
    rCoord ℝ (lam t) (lam_pos t) 0 x + rCoord ℝ (lam t) (lam_pos t) 1 (reflect ℝ x)
  rw [map_sub (reflect ℝ), map_smul (reflect ℝ), reflect_qCoord, h, h]

theorem upperRes_resolvent (t : ℝ) :
    upperRes 1 zero_lt_one * (1 - (t ^ 2) • qCoord ℝ (lam t) (lam_pos t)) =
      upperRes (lam t) (lam_pos t) := by
  have h (j : Fin 2) (z : EucL2 ℝ) :
      rCoord ℝ 1 zero_lt_one j (z - (t ^ 2) • qCoord ℝ (lam t) (lam_pos t) z) =
        rCoord ℝ (lam t) (lam_pos t) j z := DFunLike.congr_fun (rCoord_resolvent t j) z
  refine ContinuousLinearMap.ext fun x => ?_
  change -rCoord ℝ 1 zero_lt_one 0 (x - (t ^ 2) • qCoord ℝ (lam t) (lam_pos t) x) +
      rCoord ℝ 1 zero_lt_one 1 (reflect ℝ (x - (t ^ 2) • qCoord ℝ (lam t) (lam_pos t) x)) =
    -rCoord ℝ (lam t) (lam_pos t) 0 x + rCoord ℝ (lam t) (lam_pos t) 1 (reflect ℝ x)
  rw [map_sub (reflect ℝ), map_smul (reflect ℝ), reflect_qCoord, h, h]

theorem diracR_resolvent (t : ℝ) :
    diracR 1 zero_lt_one * (1 - (t ^ 2) • diracQ (lam t) (lam_pos t)) =
      diracR (lam t) (lam_pos t) := by
  refine ContinuousLinearMap.ext fun y => PiLp.ext fun i => ?_
  change diracR 1 zero_lt_one (y - (t ^ 2) • diracQ (lam t) (lam_pos t) y) i =
    diracR (lam t) (lam_pos t) y i
  fin_cases i
  · change diracR 1 zero_lt_one (y - (t ^ 2) • diracQ (lam t) (lam_pos t) y) 0 =
      diracR (lam t) (lam_pos t) y 0
    rw [diracR_apply_zero, diracR_apply_zero, PiLp.sub_apply, PiLp.smul_apply, diracQ_apply]
    exact congrArg (fun T : Op ℝ => T (y 1)) (upperRes_resolvent t)
  · change diracR 1 zero_lt_one (y - (t ^ 2) • diracQ (lam t) (lam_pos t) y) 1 =
      diracR (lam t) (lam_pos t) y 1
    rw [diracR_apply_one, diracR_apply_one, PiLp.sub_apply, PiLp.smul_apply, diracQ_apply]
    exact congrArg (fun T : Op ℝ => T (y 0)) (lowerRes_resolvent t)

end Bost.KK.Bott11.Plane
