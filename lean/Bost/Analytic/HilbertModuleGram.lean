module

public import Bost.Analytic.InternalTensorPairing
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section

noncomputable section
open scoped CStarAlgebra

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M : HilbertModule ℂ B) {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : ContinuousFunctionalCalculus ℝ (CStarMatrix ι ι B) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

local instance : NonnegSpectrumClass ℝ (CStarMatrix ι ι B) :=
  CStarAlgebra.instNonnegSpectrumClass

def gramMatrix (x : ι → M.V) : CStarMatrix ι ι B := CStarMatrix.ofMatrix fun i j => M.inner (x i) (x j)

omit [PartialOrder B] [StarOrderedRing B] [Fintype ι] [DecidableEq ι] in
@[simp] theorem gramMatrix_apply (x : ι → M.V) (i j : ι) :
    M.gramMatrix x i j = M.inner (x i) (x j) := rfl

private theorem star_mul_self_eq_zero {D : Type*} [NonUnitalNormedRing D] [StarRing D] [CStarRing D]
    {x : D} (h : star x * x = 0) : x = 0 := by
  have he := CStarRing.norm_star_mul_self (x := x)
  rw [h, norm_zero] at he
  exact norm_eq_zero.mp (mul_self_eq_zero.mp he.symm)

omit [DecidableEq ι] in
theorem gramMatrix_compression_diag (x : ι → M.V) (Q : CStarMatrix ι ι B) (k : ι) :
    0 ≤ (star Q * M.gramMatrix x * Q) k k := by
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, M.gramMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm, M.gram_quadratic_form Finset.univ x (fun i => Q i k)]
  obtain ⟨b, hb⟩ := M.inner_positive (∑ i, M.right (Q i k) (x i))
  rw [hb]
  exact star_mul_self_nonneg _

theorem gramMatrix_nonneg (x : ι → M.V) : 0 ≤ M.gramMatrix x := by
  let A := M.gramMatrix x
  have hA : IsSelfAdjoint A := CStarMatrix.ext fun i j => M.inner_star (x j) (x i)
  let Q := A⁻
  have hQpos : 0 ≤ Q := CFC.negPart_nonneg A
  have hQ : star Q = Q := hQpos.isSelfAdjoint.star_eq
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQpos
  let P := S * Q
  have he : star Q * A * Q = -(star P * P) := calc
    _ = (Q * A⁺ - Q * Q) * Q := by
      rw [hQ, ← mul_sub]
      exact congrArg (fun Z => Q * Z * Q) (CFC.posPart_sub_negPart A hA).symm
    _ = -(Q * Q * Q) := by
      rw [show Q * A⁺ = 0 from CFC.negPart_mul_posPart A, zero_sub, neg_mul]
    _ = _ := by
      congr 1
      change Q * Q * Q = star (S * Q) * (S * Q)
      rw [star_mul, hQ]
      calc
        _ = Q * (star S * S) * Q := by rw [← hS]
        _ = _ := by simp only [mul_assoc]
  have hpzero : P = 0 := by
    apply CStarMatrix.ext
    intro i k
    have hdiag := M.gramMatrix_compression_diag x Q k
    change 0 ≤ (star Q * A * Q) k k at hdiag
    rw [he, CStarMatrix.neg_apply, neg_nonneg, CStarMatrix.mul_apply] at hdiag
    simp only [CStarMatrix.star_apply] at hdiag
    have hi : star (P i k) * P i k ≤ 0 :=
      (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => star_mul_self_nonneg (P j k))
        (Finset.mem_univ i)).trans hdiag
    exact star_mul_self_eq_zero (le_antisymm hi (star_mul_self_nonneg _))
  have hz : Q = 0 := by
    apply star_mul_self_eq_zero
    rw [hQ]
    calc
      Q * Q = (star S * S) * Q := congrArg (· * Q) hS
      _ = star S * (S * Q) := mul_assoc _ _ _
      _ = 0 := by rw [show S * Q = 0 from hpzero, mul_zero]
  exact (CFC.negPart_eq_zero_iff A hA).mp hz

theorem gramMatrix_factor (x : ι → M.V) : ∃ S, M.gramMatrix x = star S * S :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (M.gramMatrix_nonneg x)

end Bost.Analytic.HilbertModule
