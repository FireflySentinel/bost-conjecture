import Mathlib

/-!
# Length functions on groups
-/

noncomputable section

namespace Bost

/-- A proper length function with at most exponential growth. -/
structure WordLen (H : Type*) [Group H] where
  len : H → ℕ
  len_one : len 1 = 0
  eq_one_of_len : ∀ g, len g = 0 → g = 1
  len_inv : ∀ g, len g⁻¹ = len g
  len_mul : ∀ g h, len (g * h) ≤ len g + len h
  finite_ball : ∀ n : ℕ, {g | len g ≤ n}.Finite
  growth : ∃ c : ℝ, ∀ n : ℕ, (({g | len g ≤ n}.ncard : ℕ) : ℝ) ≤ Real.exp (c * (n + 1))

/-- The weight `e^{a|g|} (1+|g|)^2`. -/
def WordLen.weight {H : Type*} [Group H] (L : WordLen H) (a : ℝ) (g : H) : ℝ :=
  Real.exp (a * L.len g) * (1 + L.len g) ^ 2

end Bost
