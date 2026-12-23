module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.Complex.Order

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ComplexOrder

namespace Bost.Asymptotic

variable {D : Type*} [CStarAlgebra D]

theorem cfc_mul_eq_zero_of_endpoints (w x : D) [IsStarNormal w]
    (hx : (w * (1 - w)) * x = 0) (f : ℂ → ℂ) (hf : Continuous f)
    (h0 : ∀ z ∈ spectrum ℂ w, z * (1 - z) = 0 → f z = 0) : cfc f w * x = 0 := by
  let e (z : ℂ) : ℂ := z * (1 - z)
  have hec : Continuous e := continuous_id.mul (continuous_const.sub continuous_id)
  have key (ε : ℝ) (hε : 0 < ε) : ‖cfc f w * x‖ ≤ ε * ‖x‖ := by
    have hS : IsCompact (spectrum ℂ w ∩ {z | ε ≤ ‖f z‖}) :=
      (spectrum.isCompact (𝕜 := ℂ) w).inter_right (isClosed_le continuous_const hf.norm)
    obtain ⟨δ, hδ, hδS⟩ : ∃ δ > 0, ∀ z ∈ spectrum ℂ w ∩ {z | ε ≤ ‖f z‖}, δ ≤ ‖e z‖ := by
      rcases (spectrum ℂ w ∩ {z | ε ≤ ‖f z‖}).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      obtain ⟨z₀, hz₀, hmin⟩ := hS.exists_isMinOn h hec.norm.continuousOn
      refine ⟨‖e z₀‖, norm_pos_iff.mpr fun h => ?_, fun z hz => hmin hz⟩
      have h2 : ε ≤ ‖f z₀‖ := hz₀.2
      rw [h0 z₀ hz₀.1 h, norm_zero] at h2
      exact absurd (hε.trans_le h2) (lt_irrefl _)
    obtain ⟨M, hM⟩ := (spectrum.isCompact (𝕜 := ℂ) w).exists_bound_of_continuousOn hf.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_gt (M / (ε * δ ^ 2))
    let g (z : ℂ) : ℂ := n * star (e z) / (1 + n * ‖e z‖ ^ 2 : ℝ)
    have hden (z : ℂ) : ((1 + n * ‖e z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hgc : Continuous g :=
      (continuous_const.mul hec.star).div (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_const.mul (hec.norm.pow 2)))) hden
    have hzero : cfc (fun z => f z * g z * e z) w * x = 0 := by
      have he : cfc e w = w * (1 - w) := by
        change cfc (fun z : ℂ => z * (1 - z)) w = _
        rw [cfc_mul (fun z : ℂ => z) (fun z => 1 - z) w, cfc_sub (fun _ : ℂ => (1 : ℂ))
          (fun z => z) w, cfc_const_one ℂ w, cfc_id' ℂ w]
      rw [cfc_mul (fun z => f z * g z) e w (hf.mul hgc).continuousOn hec.continuousOn, he,
        mul_assoc, hx, mul_zero]
    have hclose : ‖cfc f w - cfc (fun z => f z * g z * e z) w‖ ≤ ε := by
      rw [← cfc_sub f (fun z => f z * g z * e z) w hf.continuousOn
        ((hf.mul hgc).mul hec).continuousOn]
      refine norm_cfc_le hε.le fun z hz => ?_
      have hpos : (0 : ℝ) < 1 + n * ‖e z‖ ^ 2 := by positivity
      have hone : 1 - g z * e z = (((1 + n * ‖e z‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
        have h : star (e z) * e z = ((‖e z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_pow]
          exact Complex.conj_mul' _
        rw [show g z * e z = n * (star (e z) * e z) / (1 + n * ‖e z‖ ^ 2 : ℝ) by
          simp only [g]; ring, h, Complex.ofReal_inv]
        have h2 := hden z
        rw [eq_comm, inv_eq_one_div, div_eq_iff h2, sub_mul, one_mul, div_mul_cancel₀ _ h2]
        push_cast
        ring
      have hsmall : ‖f z‖ * ‖1 - g z * e z‖ ≤ ε := by
        rw [hone, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          mul_inv_le_iff₀ hpos]
        rcases le_or_gt ε ‖f z‖ with h | h
        · have hδz : δ ≤ ‖e z‖ := hδS z ⟨hz, h⟩
          have h1 : M < n * (ε * δ ^ 2) := (div_lt_iff₀ (by positivity)).mp hn
          have h2 : n * (ε * δ ^ 2) ≤ ε * (n * ‖e z‖ ^ 2) := by
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hδ.le hδz 2) (Nat.cast_nonneg _)) hε.le
          refine (hM z hz).trans ((h1.le.trans h2).trans ?_)
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hε.le
        · exact h.le.trans (le_mul_of_one_le_right hε.le
            (le_add_of_nonneg_right (by positivity)))
      rw [show f z - f z * g z * e z = f z * (1 - g z * e z) by ring, norm_mul]
      exact hsmall
    calc ‖cfc f w * x‖ = ‖(cfc f w - cfc (fun z => f z * g z * e z) w) * x‖ := by
          rw [sub_mul, hzero, sub_zero]
      _ ≤ ε * ‖x‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hclose (norm_nonneg _))
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun η hη => ?_)
  have h := key (η / (‖x‖ + 1)) (by positivity)
  rw [zero_add]
  refine h.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le

end Bost.Asymptotic
