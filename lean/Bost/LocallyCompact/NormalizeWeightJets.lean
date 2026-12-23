module

public import Bost.LocallyCompact.FitDerivativeRemainder
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

noncomputable section
open Set Function
open scoped ContDiff

namespace Bost.LocallyCompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type*} [Fintype I]

theorem exists_normalizedWeight_jet_bound_of_denominator (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*} [Fintype I]
      (f : I → E → ℝ) (_ : ∀ i, ContDiff ℝ ∞ (f i)) (_ : ∀ i x, 0 ≤ f i x)
      (W : E → ℝ), ContDiff ℝ ∞ W → (∀ y, 0 < W y) → ∀ (x : E), (∑ i, f i x) ≤ W x → ∀ {D : ℝ}, 1 ≤ D →
      (∀ j, 1 ≤ j → j ≤ m → (∑ i, ‖iteratedFDeriv ℝ j (f i) x‖)/W x ≤ D^j) →
      (∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j W x‖/W x ≤ D^j) →
      (∑ i, ‖iteratedFDeriv ℝ m (fun y => f i y/W y) x‖) ≤ C*D^m := by
  let invJet (j : ℕ) := ‖iteratedFDeriv ℝ j (Inv.inv : ℝ → ℝ) 1‖
  let C₀ := ∑ j ∈ Finset.range (m+1), invJet j
  have hC₀ : 0 ≤ C₀ := by unfold C₀ invJet; positivity
  refine ⟨(2:ℝ)^m*(m.factorial:ℝ)*C₀,by positivity,
    fun {E} _ _ {I} _ f hf hpos W hW hw x hmass {D} hD hbounds hWbounds => ?_⟩
  let q := fun i y => f i y/W x
  let Z := fun y => W y/W x
  have hZ (y : E) : 0 < Z y := div_pos (hw y) (hw x)
  have hZx : Z x = 1 := div_self (hw x).ne'
  have hq (i : I) : ContDiff ℝ ∞ (q i) := (hf i).div_const _
  have hz : ContDiff ℝ ∞ Z := hW.div_const _
  have hsum (j : ℕ) (hj : j ≤ m) : (∑ i, ‖iteratedFDeriv ℝ j (q i) x‖) ≤ D^j := by
    by_cases hzero : j = 0
    · subst j
      simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hpos _ _) (hw x).le),q,pow_zero]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul,← div_eq_mul_inv]
      exact (div_le_one (hw x)).mpr hmass
    · have he (i : I) : iteratedFDeriv ℝ j (q i) x =
          (W x)⁻¹ • iteratedFDeriv ℝ j (f i) x := by
        have he' : q i = fun y => (W x)⁻¹ • f i y := funext fun y => div_eq_inv_mul _ _
        rw [he',iteratedFDeriv_const_smul_apply' ((hf i).of_le (by simp : (j:ℕ∞ω) ≤ ∞)).contDiffAt]
      simp_rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hw x).le),← Finset.mul_sum,← div_eq_inv_mul]
      exact hbounds j (Nat.pos_of_ne_zero hzero) hj
  have hden (j : ℕ) (hposj : 1 ≤ j) (hj : j ≤ m) : ‖iteratedFDeriv ℝ j Z x‖ ≤ D^j := by
    have he : Z = fun y => (W x)⁻¹ • W y := funext fun y => div_eq_inv_mul _ _
    rw [he,iteratedFDeriv_const_smul_apply' (hW.of_le (by simp : (j:ℕ∞ω) ≤ ∞)).contDiffAt,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hw x).le),← div_eq_inv_mul]
    exact hWbounds j hposj hj
  have hInv (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (fun y => (Z y)⁻¹) x‖ ≤ (m.factorial:ℝ)*C₀*D^j := by
    have he := norm_iteratedFDeriv_comp_le' (t := ({0} : Set ℝ)ᶜ)
      (range_subset_iff.mpr fun y => (hZ y).ne') isClosed_singleton.isOpen_compl.uniqueDiffOn
      (contDiffOn_inv ℝ) hz (n := j) (by simp) x (C := C₀) (D := D)
      (fun k hk => by
        rw [hZx,iteratedFDerivWithin_of_isOpen _ isClosed_singleton.isOpen_compl (by norm_num)]
        exact Finset.single_le_sum (f := invJet) (fun k _ => norm_nonneg _) (Finset.mem_range.mpr (by omega)))
      (fun k hk hk' => hden k hk (hk'.trans hj))
    exact he.trans (by gcongr)
  have hnorm (i : I) (y : E) : f i y/W y = q i y*(Z y)⁻¹ := by
    change f i y/W y = (f i y/W x)*(W y/W x)⁻¹
    field_simp [(hw x).ne',(hw y).ne']
  simp_rw [hnorm]
  have hr := hz.inv fun y => (hZ y).ne'
  refine (Finset.sum_le_sum fun i _ => norm_iteratedFDeriv_mul_le (hq i) hr x (n := m) (by simp)).trans ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*(∑ i, ‖iteratedFDeriv ℝ k (q i) x‖)*
        ‖iteratedFDeriv ℝ (m-k) (fun y => (Z y)⁻¹) x‖ := by
      exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul,← Finset.mul_sum]; rfl
    _ ≤ ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*D^k*((m.factorial:ℝ)*C₀*D^(m-k)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hsum k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (by positivity))
        (hInv (m-k) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = _ := by
      have he (k : ℕ) (hk : k ∈ Finset.range (m+1)) :
          (m.choose k:ℝ)*D^k*((m.factorial:ℝ)*C₀*D^(m-k)) = (m.choose k:ℝ)*((m.factorial:ℝ)*C₀*D^m) := by
        rw [show (m.choose k:ℝ)*D^k*((m.factorial:ℝ)*C₀*D^(m-k)) =
          (m.choose k:ℝ)*((m.factorial:ℝ)*C₀*(D^k*D^(m-k))) by ring,← pow_add,
          Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      rw [Finset.sum_congr rfl he,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
      ring

theorem exists_normalizedWeight_jet_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*} [Fintype I]
      (f : I → E → ℝ) (_ : ∀ i, ContDiff ℝ ∞ (f i)) (_ : ∀ i x, 0 ≤ f i x)
      (b : ℝ), 0 < b → ∀ (x : E) {D : ℝ}, 1 ≤ D →
      (∀ j, 1 ≤ j → j ≤ m → (∑ i, ‖iteratedFDeriv ℝ j (f i) x‖)/(b+∑ i, f i x) ≤ D^j) →
      (∑ i, ‖iteratedFDeriv ℝ m (fun y => f i y/(b+∑ i, f i y)) x‖) ≤ C*D^m := by
  obtain ⟨C,hC,h⟩ := exists_normalizedWeight_jet_bound_of_denominator m
  refine ⟨C,hC,fun {E} _ _ {I} _ f hf hpos b hb x {D} hD hbounds => ?_⟩
  let W := fun y => b+∑ i, f i y
  have hW : ContDiff ℝ ∞ W := contDiff_const.add (ContDiff.sum fun i _ => hf i)
  refine h f hf hpos W hW (fun y => add_pos_of_pos_of_nonneg hb (Finset.sum_nonneg fun i _ => hpos i y))
    x (le_add_of_nonneg_left hb.le) hD hbounds (fun j hposj hj => ?_)
  have he : W = (fun _ => b) + (fun y => ∑ i, f i y) := rfl
  rw [he,iteratedFDeriv_add_apply contDiff_const.contDiffAt (ContDiff.sum (fun i _ => (hf i).of_le (by simp))).contDiffAt,
    iteratedFDeriv_const_of_ne (by omega : j ≠ 0),Pi.zero_apply,zero_add,
    iteratedFDeriv_fun_sum_apply (fun i _ => ((hf i).of_le (by simp)).contDiffAt)]
  exact (div_le_div_of_nonneg_right (norm_sum_le _ _)
    (add_nonneg hb.le (Finset.sum_nonneg fun i _ => hpos i x))).trans (hbounds j hposj hj)

end Bost.LocallyCompact
