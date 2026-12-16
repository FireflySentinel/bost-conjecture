import Bost.An.Channel.Construction

noncomputable section
namespace Bost.An
variable {H : Type} [Group H]

/-- [5, Prop. 4.2]: the constant in the Fisher bound depends only on the metric; the bound for the
higher derivatives is polynomial in `ε⁻¹` for each radius. -/
theorem exists_channel (L : WordLen H) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ r : ℕ, 1 ≤ r → ∃ (B₀ : ℝ) (e : ℕ),
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 →
      Nonempty (SpatialChannel L r (6 * r) ε (C₀ * (ε⁻¹) ^ 10) (B₀ * (ε⁻¹) ^ e)) ∧
      Nonempty (SpatialChannel L r r ε (C₀ * r ^ 10 * (ε⁻¹) ^ 10) (B₀ * (ε⁻¹) ^ e)) := by
  exact Ch.channels L

theorem exists_centreField (L : WordLen H) (r : ℕ) (hr : 1 ≤ r) :
    ∃ (N : ℕ) (B : ℝ), Nonempty (CentreField L r N B) := exists_centreField' L r hr

end Bost.An
