module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.Module

@[expose] public section

namespace Bost.Asymptotic

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem one_sub_blend (a : A) (τ : ℝ) :
    1 - (((1 - τ : ℝ) : ℂ) • a + (τ : ℂ) • 1) =
      ((1 - τ : ℝ) : ℂ) • (1 - a) + (τ : ℂ) • (0 : A) := by
  simp only [Complex.ofReal_sub, Complex.ofReal_one]
  module

theorem blend_commutator (m τ : ℝ) (a F : A) :
    ((m : ℂ) • (((1 - τ : ℝ) : ℂ) • a + (τ : ℂ) • 1)) * F -
        F * ((m : ℂ) • (((1 - τ : ℝ) : ℂ) • a + (τ : ℂ) • 1)) =
      ((m * (1 - τ) : ℝ) : ℂ) • (a * F - F * a) := by
  simp only [Complex.ofReal_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul,
    mul_one]
  module

theorem blend_sub_blend (m τ : ℝ) (a b : A) :
    (m : ℂ) • (((1 - τ : ℝ) : ℂ) • a + (τ : ℂ) • 1) -
        (m : ℂ) • (((1 - τ : ℝ) : ℂ) • b + (τ : ℂ) • 1) =
      ((m * (1 - τ) : ℝ) : ℂ) • (a - b) := by
  rw [Complex.ofReal_mul]
  module

theorem one_sub_smul_eq (m : ℝ) (V : A) :
    1 - (m : ℂ) • V = ((1 - m : ℝ) : ℂ) • 1 + (m : ℂ) • (1 - V) := by
  simp only [Complex.ofReal_sub, Complex.ofReal_one]
  module

theorem blend_parameter_sub (m τ σ : ℝ) (U : A) :
    (m : ℂ) • (((1 - τ : ℝ) : ℂ) • U + (τ : ℂ) • 1) -
        (m : ℂ) • (((1 - σ : ℝ) : ℂ) • U + (σ : ℂ) • 1) =
      (m : ℂ) • (((τ - σ : ℝ) : ℂ) • (1 - U)) := by
  rw [← smul_sub]
  congr 1
  simp only [Complex.ofReal_sub, Complex.ofReal_one]
  module

theorem blend_defect_mul (τ : ℝ) (a k : A) :
    (1 - (((1 - τ : ℝ) : ℂ) • a + (τ : ℂ) • 1)) * k = -(((1 - τ : ℝ) : ℂ) • (a * k - k)) := by
  rw [one_sub_blend, smul_zero, add_zero, smul_mul_assoc, sub_mul, one_mul, ← smul_neg, neg_sub]

end Algebra

theorem norm_one_sub_le_of_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (h0 : 0 ≤ a) (h1 : ‖a‖ ≤ 1) : ‖1 - a‖ ≤ 1 := by
  have h := (CStarAlgebra.norm_le_iff_le_algebraMap a zero_le_one h0).mp h1
  rw [map_one] at h
  refine (CStarAlgebra.norm_le_iff_le_algebraMap (1 - a) zero_le_one (sub_nonneg.mpr h)).mpr ?_
  rw [map_one]
  exact sub_le_self _ h0

theorem norm_blend_le {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] {a b : A}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    ‖((1 - m : ℝ) : ℂ) • a + (m : ℂ) • b‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr h1), Real.norm_of_nonneg h0]
  have h2 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h1)
  have h3 := mul_le_mul_of_nonneg_left hb h0
  linarith

end Bost.Asymptotic
