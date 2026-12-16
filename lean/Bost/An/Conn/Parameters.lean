import Bost.An.Conn.Scales

/-! # Uniform parameters for all levels -/
noncomputable section
namespace Bost.An
variable {H : Type} [Group H] {L : WordLen H}

def SpatialChannel.enlarge {r r' ε a B B' : ℝ} (A : SpatialChannel L r r' ε a B) (h : B ≤ B') :
    SpatialChannel L r r' ε a B' where
  toSmoothField := A.toSmoothField
  K := A.K
  patterns := A.patterns
  K_patterns := A.K_patterns
  K_symm := A.K_symm
  K_abs := A.K_abs
  K_inv := A.K_inv
  mass := A.mass
  gain := A.gain
  deriv_zero := A.deriv_zero
  fisher := A.fisher
  deriv_bound := fun P hP js hj => (A.deriv_bound P hP js hj).trans h

def CentreField.enlarge {r B B' : ℝ} {N : ℕ} (A : CentreField L r N B) (h : B ≤ B') :
    CentreField L r N B' where
  Y := A.Y
  patterns := A.patterns
  equivar := A.equivar
  supp := A.supp
  smooth := A.smooth
  nonneg := A.nonneg
  prob := A.prob
  mass := A.mass
  card := A.card
  deriv_bound := fun P hP js hj => (A.deriv_bound P hP js hj).trans h

namespace Cn
variable (f : Fix)
theorem Fix.eps_pos (j : ℕ) : 0 < f.eps j :=
  div_pos f.εs_pos (by positivity)

theorem Fix.eps_le (j : ℕ) : f.eps j ≤ 1 / 1000 :=
  (div_le_self f.εs_pos.le (one_le_pow₀ (by simp))).trans f.εs_le

theorem rad_succ_lt {j : ℕ} (h : j < f.J) (R : ℕ) :
    rad R f.J (j+1) = 6 * rad R f.J j := by
  simp only [rad, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h), pow_succ]
  ring

theorem rad_succ_ge {j : ℕ} (h : f.J ≤ j) (R : ℕ) :
    rad R f.J (j+1) = rad R f.J j := by
  simp only [rad, min_eq_right h, min_eq_right (h.trans (Nat.le_succ _))]

/-- A single polynomial in the level suffices, as there are only finitely many radii. -/
theorem exists_par (hch : ∀ r : ℕ, 1 ≤ r → ∃ (B₀ : ℝ) (e : ℕ),
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 →
      Nonempty (SpatialChannel L r (6 * r) ε (f.C₀ * (ε⁻¹) ^ 10) (B₀ * (ε⁻¹) ^ e)) ∧
      Nonempty (SpatialChannel L r r ε (f.C₀ * r ^ 10 * (ε⁻¹) ^ 10) (B₀ * (ε⁻¹) ^ e)))
    (R : ℕ) (hR : 4 ≤ R) : ∃ p : Par L f, p.R = R := by
  classical
  have hr (k : ℕ) : 1 ≤ rad R f.J k := by change 0 < rad R f.J k; unfold rad; positivity
  obtain ⟨N, Bc, ⟨cf⟩⟩ := exists_centreField L _ (hr f.J)
  choose D e hD using fun k => hch _ (hr k)
  let T := Finset.range (f.J + 1)
  let d := fun k => D k * f.εs⁻¹ ^ e k
  have hT : T.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let B := max 1 (max Bc (T.sup' hT d))
  let E := 2 * T.sup e
  have hB : 1 ≤ B := le_max_left _ _
  have hc : Bc ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hk (j : ℕ) : min j f.J ∈ T := Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))
  have hbound (j : ℕ) :
      D (min j f.J) * (f.eps j)⁻¹ ^ e (min j f.J) ≤ B * (1 + (j : ℝ)) ^ E := by
    have h₁ : d (min j f.J) ≤ B := (Finset.le_sup' d (hk j)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    have h₂ : 2 * e (min j f.J) ≤ E := Nat.mul_le_mul_left _ (Finset.le_sup (f := e) (hk j))
    rw [Fix.eps, inv_div, div_eq_mul_inv, mul_comm _ f.εs⁻¹, mul_pow, ← mul_assoc, ← pow_mul]
    exact mul_le_mul h₁ (pow_le_pow_right₀ (by simp) h₂) (by positivity) (by linarith)
  have hA (j : ℕ) : Nonempty (SpatialChannel L (rad R f.J j) (rad R f.J (j + 1)) (f.eps j)
      (f.ach R j) (B * (1 + j) ^ E)) := by
    have h := hD (min j f.J) (f.eps j) (f.eps_pos j) (f.eps_le j)
    have he : rad R f.J (min j f.J) = rad R f.J j := by simp [rad]
    rw [he] at h
    by_cases hlt : j < f.J
    · rw [rad_succ_lt f hlt, Nat.cast_mul, Nat.cast_ofNat, Fix.ach, ite_eq_left hlt]
      exact ⟨h.1.some.enlarge (hbound j)⟩
    · rw [rad_succ_ge f (not_lt.mp hlt), Fix.ach, ite_eq_right hlt]
      exact ⟨h.2.some.enlarge (hbound j)⟩
  exact ⟨⟨R, hR, B, E, hB, fun j => (hA j).some, N, cf.enlarge hc⟩, rfl⟩

end Cn
end Bost.An
