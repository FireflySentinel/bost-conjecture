module

public import Bost.An.Conn.Total

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {L : WordLen H}

theorem small_rpow (C : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^(-a) ≤ b := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^(-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have h' := h.const_mul C
  rw [mul_zero] at h'
  exact h'.eventually (ge_mem_nhds hb)

open Par in
theorem connExists_of_channel (hch : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ r : ℕ, 1 ≤ r → ∃ (B₀ : ℝ) (e : ℕ),
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 →
      Nonempty (SpatialChannel L r (6 * r) ε (C₀ * (ε⁻¹) ^ 10) (B₀ * (ε⁻¹) ^ e)) ∧
      Nonempty (SpatialChannel L r r ε (C₀ * r ^ 10 * (ε⁻¹) ^ 10) (B₀ * (ε⁻¹) ^ e))) :
    ConnExists L := by
  obtain ⟨C,hC,hch⟩ := hch
  obtain ⟨f,γ,rfl,hf⟩ := exists_good hC
  apply connExists_of_curv hf
  intro ζ hζ
  have hk : 0 < κ+1 := by linarith [κ_nonneg]
  let ε := ζ/(2*(κ+1))
  have hε : 0 < ε := by unfold ε; positivity
  have h₁ := small_rpow f.lagC (by norm_num : 0 < (1:ℝ)/8) (by positivity : 0 < ε^2/2)
  have h₂ := small_rpow (√2) (by norm_num : 0 < (1:ℝ)/4) hε
  obtain ⟨R,hr,h₁,h₂⟩ := ((eventually_ge_atTop (4:ℕ)).and (h₁.and h₂)).exists
  obtain ⟨p,hp⟩ := exists_par (L := L) f hch R hr
  subst R
  refine ⟨p,?_⟩
  filter_upwards [small_rpow p.trC (by norm_num : (0:ℝ) < 3/8)
    (by positivity : 0 < ε^2/2)] with n hn
  intro hadm
  refine hadm.curv hε.le h₁ hn ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) hk.le).trans (le_of_eq ?_)
  unfold ε
  field_simp
  ring

end Bost.An.Cn
