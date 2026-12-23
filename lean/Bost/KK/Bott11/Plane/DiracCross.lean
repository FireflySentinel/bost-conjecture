module

public import Bost.KK.Bott11.Plane.DiracShift

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Topology FourierTransform SchwartzMap
open MeasureTheory Filter ContinuousLinearMap Bost.KK.BottDirac

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

theorem upperRes_lowerRes :
    upperRes 1 zero_lt_one * lowerRes 1 zero_lt_one =
      qCoord ℝ 1 zero_lt_one - qCoord ℝ 1 zero_lt_one * qCoord ℝ 1 zero_lt_one := by
  have hs : reflect ℝ * reflect ℝ = 1 := reflect_square ℝ
  have h0 : reflect ℝ * rCoord ℝ 1 zero_lt_one 0 = rCoord ℝ 1 zero_lt_one 0 * reflect ℝ :=
    ContinuousLinearMap.ext fun x => reflect_rCoord_zero _ _ x
  have h1 : reflect ℝ * rCoord ℝ 1 zero_lt_one 1 = -(rCoord ℝ 1 zero_lt_one 1 * reflect ℝ) :=
    ContinuousLinearMap.ext fun x => reflect_rCoord_one _ _ x
  exact (cross_identity _ (rCoord ℝ 1 zero_lt_one 0) (rCoord ℝ 1 zero_lt_one 1) (reflect ℝ) hs h0 h1
    (rCoord_commute _ _ _ _ 0 1) (Or.inl rfl)).trans rCoord_square_sum

theorem lowerRes_upperRes :
    lowerRes 1 zero_lt_one * upperRes 1 zero_lt_one =
      qCoord ℝ 1 zero_lt_one - qCoord ℝ 1 zero_lt_one * qCoord ℝ 1 zero_lt_one := by
  have hs : reflect ℝ * reflect ℝ = 1 := reflect_square ℝ
  have h0 : reflect ℝ * rCoord ℝ 1 zero_lt_one 0 = rCoord ℝ 1 zero_lt_one 0 * reflect ℝ :=
    ContinuousLinearMap.ext fun x => reflect_rCoord_zero _ _ x
  have h1 : reflect ℝ * rCoord ℝ 1 zero_lt_one 1 = -(rCoord ℝ 1 zero_lt_one 1 * reflect ℝ) :=
    ContinuousLinearMap.ext fun x => reflect_rCoord_one _ _ x
  have h := cross_identity (-rCoord ℝ 1 zero_lt_one 0) (rCoord ℝ 1 zero_lt_one 0)
    (rCoord ℝ 1 zero_lt_one 1) (reflect ℝ) hs h0 h1 (rCoord_commute _ _ _ _ 0 1) (Or.inr rfl)
  rw [neg_neg] at h
  exact h.trans rCoord_square_sum

end Bost.KK.Bott11.Plane
