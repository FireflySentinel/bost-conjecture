module

public import Bost.LocallyCompact.RealCliffordSymbol
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

noncomputable section

namespace Bost.LocallyCompact

variable {V A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [CStarRing A] [NormOneClass A]

theorem norm_radialCliffordSymbol (ρ : EuclideanClifford V →⋆ₐ[ℝ] A) (v : V) :
    ‖ρ (radialCliffordSymbol V v)‖ = ‖v‖ / Real.sqrt (1 + ‖v‖ ^ 2) := by
  let c := CliffordAlgebra.ι (negativeEuclideanForm V) v
  have hc : star c * c = algebraMap ℝ (EuclideanClifford V) (‖v‖ ^ 2) := by
    change star (CliffordAlgebra.ι _ v) * CliffordAlgebra.ι _ v = _
    rw [CliffordAlgebra.star_ι, neg_mul, CliffordAlgebra.ι_sq_scalar, negativeEuclideanForm_apply, map_neg,
      neg_neg]
  have hprod : star (ρ c) * ρ c = algebraMap ℝ A (‖v‖ ^ 2) := by
    rw [← map_star, ← map_mul, hc]
    exact ρ.toAlgHom.commutes _
  have hNorm : ‖ρ c‖ = ‖v‖ := by
    have h := CStarRing.norm_star_mul_self (x := ρ c)
    rw [hprod, Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg (sq_nonneg _)] at h
    nlinarith [norm_nonneg (ρ c), norm_nonneg v]
  change ‖ρ ((Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • c)‖ = _
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hNorm,
    div_eq_mul_inv, mul_comm]

theorem norm_radialCliffordSymbol_lt_one (ρ : EuclideanClifford V →⋆ₐ[ℝ] A) (v : V) :
    ‖ρ (radialCliffordSymbol V v)‖ < 1 := by
  rw [norm_radialCliffordSymbol]
  have h : 0 < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  apply (div_lt_iff₀ h).2
  rw [one_mul]
  exact (Real.sqrt_sq (norm_nonneg v)).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith))

end Bost.LocallyCompact
