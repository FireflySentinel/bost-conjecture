module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Basic

@[expose] public section

open scoped BigOperators

namespace Bost.Analytic

variable {G X : Type*} [Group G] [MulAction G X]

noncomputable def cutoffCoefficient (c : X → ℝ) (g : G) (x : X) : ℝ :=
  Real.sqrt (c x * c (g⁻¹ • x))

theorem cutoffCoefficient_mul (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) (g h : G) (x : X) :
    cutoffCoefficient c h x * cutoffCoefficient c (h⁻¹ * g) (h⁻¹ • x) =
      cutoffCoefficient c g x * c (h⁻¹ • x) := by
  simp only [cutoffCoefficient, mul_inv_rev, inv_inv, smul_smul, mul_assoc, mul_inv_cancel,
    mul_one]
  rw [Real.sqrt_mul (hc x), Real.sqrt_mul (hc (h⁻¹ • x)),
    Real.sqrt_mul (hc x)]
  calc
    Real.sqrt (c x) * Real.sqrt (c (h⁻¹ • x)) *
        (Real.sqrt (c (h⁻¹ • x)) * Real.sqrt (c (g⁻¹ • x))) =
      Real.sqrt (c x) * Real.sqrt (c (g⁻¹ • x)) * (Real.sqrt (c (h⁻¹ • x))) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (hc _)]

theorem cutoffCoefficient_convolution (c : X → ℝ) (hc : ∀ x, 0 ≤ c x)
    (D : Finset G) (g : G) (x : X) (hD : ∑ h ∈ D, c (h⁻¹ • x) = 1) :
    (∑ h ∈ D, cutoffCoefficient c h x * cutoffCoefficient c (h⁻¹ * g) (h⁻¹ • x)) =
      cutoffCoefficient c g x := by
  simp_rw [cutoffCoefficient_mul c hc]
  rw [← Finset.mul_sum, hD, mul_one]

theorem cutoffCoefficient_adjoint (c : X → ℝ) (g : G) (x : X) :
    cutoffCoefficient c g⁻¹ (g⁻¹ • x) = cutoffCoefficient c g x := by
  simp [cutoffCoefficient, smul_smul, mul_comm]

end Bost.Analytic
