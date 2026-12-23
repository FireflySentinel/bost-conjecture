module

public import Bost.KK.Bott11.Plane.DiracResolvent

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Topology FourierTransform SchwartzMap
open MeasureTheory Filter ContinuousLinearMap Bost.KK.BottDirac

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

def lowerRes (a : ℝ) (ha : 0 < a) : Op ℝ := rCoord ℝ a ha 0 + rCoord ℝ a ha 1 * reflect ℝ

def upperRes (a : ℝ) (ha : 0 < a) : Op ℝ := -rCoord ℝ a ha 0 + rCoord ℝ a ha 1 * reflect ℝ

def diracQ (a : ℝ) (ha : 0 < a) : SOp ℝ := tensorMat ℝ 1 (qCoord ℝ a ha)

def diracR (a : ℝ) (ha : 0 < a) : SOp ℝ :=
  tensorMat ℝ (lowerUnit ℝ) (lowerRes a ha) + tensorMat ℝ (upperUnit ℝ) (upperRes a ha)

theorem diracQ_apply (a : ℝ) (ha : 0 < a) (y : HS ℝ) (i : Spin) :
    diracQ a ha y i = qCoord ℝ a ha (y i) := tensorMat_one_apply ℝ _ y i

theorem diracR_apply_zero (a : ℝ) (ha : 0 < a) (y : HS ℝ) :
    diracR a ha y 0 = upperRes a ha (y 1) := by
  rw [diracR, add_apply, PiLp.add_apply, tensorMat_apply, tensorMat_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp [lowerUnit, upperUnit]

theorem diracR_apply_one (a : ℝ) (ha : 0 < a) (y : HS ℝ) :
    diracR a ha y 1 = lowerRes a ha (y 0) := by
  rw [diracR, add_apply, PiLp.add_apply, tensorMat_apply, tensorMat_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp [lowerUnit, upperUnit]

theorem F_apply_zero (y : HS ℝ) : F ℝ y 0 = upperEntry ℝ (y 1) := by
  rw [F, add_apply, PiLp.add_apply, tensorMat_apply, tensorMat_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp [lowerUnit, upperUnit]

theorem F_apply_one (y : HS ℝ) : F ℝ y 1 = lowerEntry ℝ (y 0) := by
  rw [F, add_apply, PiLp.add_apply, tensorMat_apply, tensorMat_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp [lowerUnit, upperUnit]

theorem diracQ_commute (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    diracQ a ha * diracQ b hb = diracQ b hb * diracQ a ha := by
  rw [diracQ, diracQ, tensorMat_mul, tensorMat_mul, qCoord_commute]

theorem lowerRes_qCoord (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    lowerRes a ha * qCoord ℝ b hb = qCoord ℝ b hb * lowerRes a ha := by
  have h (j : Fin 2) (y : EucL2 ℝ) : rCoord ℝ a ha j (qCoord ℝ b hb y) =
      qCoord ℝ b hb (rCoord ℝ a ha j y) :=
    DFunLike.congr_fun (rCoord_qCoord_commute a b ha hb j) y
  refine ContinuousLinearMap.ext fun x => ?_
  change rCoord ℝ a ha 0 (qCoord ℝ b hb x) + rCoord ℝ a ha 1 (reflect ℝ (qCoord ℝ b hb x)) =
    qCoord ℝ b hb (rCoord ℝ a ha 0 x + rCoord ℝ a ha 1 (reflect ℝ x))
  rw [reflect_qCoord, map_add, h, h]

theorem upperRes_qCoord (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    upperRes a ha * qCoord ℝ b hb = qCoord ℝ b hb * upperRes a ha := by
  have h (j : Fin 2) (y : EucL2 ℝ) : rCoord ℝ a ha j (qCoord ℝ b hb y) =
      qCoord ℝ b hb (rCoord ℝ a ha j y) :=
    DFunLike.congr_fun (rCoord_qCoord_commute a b ha hb j) y
  refine ContinuousLinearMap.ext fun x => ?_
  change -rCoord ℝ a ha 0 (qCoord ℝ b hb x) + rCoord ℝ a ha 1 (reflect ℝ (qCoord ℝ b hb x)) =
    qCoord ℝ b hb (-rCoord ℝ a ha 0 x + rCoord ℝ a ha 1 (reflect ℝ x))
  rw [reflect_qCoord, map_add, map_neg, h, h]

theorem diracR_diracQ (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    diracR a ha * diracQ b hb = diracQ b hb * diracR a ha := by
  rw [diracR, diracQ, add_mul, mul_add, tensorMat_mul, tensorMat_mul, tensorMat_mul, tensorMat_mul,
    mul_one, mul_one, one_mul, one_mul, lowerRes_qCoord, upperRes_qCoord]

end Bost.KK.Bott11.Plane
