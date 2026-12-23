module

public import Bost.LocallyCompact.CosetGibbs
public import Bost.LocallyCompact.FitDerivativeRemainder
public import Bost.LocallyCompact.NormalizeWeightJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

noncomputable section
open Set Filter
open scoped Classical ContDiff Topology

namespace Bost.LocallyCompact

def cutoffExponential (a b c Λ : ℝ) (s : ℝ) : ℝ :=
  (scoreCutoff a b s)^2*Real.exp (Λ*(s-c))

private theorem contDiff_scoreCutoff_sq (a b : ℝ) :
    ContDiff ℝ ∞ (fun s => (scoreCutoff a b s)^2) := by
  unfold scoreCutoff
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).pow _

private theorem cutoffExponential_contDiff (a b c Λ : ℝ) : ContDiff ℝ ∞ (cutoffExponential a b c Λ) :=
  (contDiff_scoreCutoff_sq a b).mul (by fun_prop)

private theorem iteratedDeriv_exponential_shift (Λ c : ℝ) (m : ℕ) (s : ℝ) :
    iteratedDeriv m (fun t => Real.exp (Λ*(t-c))) s = Λ^m*Real.exp (Λ*(s-c)) := by
  have h := congrFun (iteratedDeriv_comp_sub_const (f := fun x : ℝ => Real.exp (Λ*x)) (n := m) (s := c)) s
  rwa [iteratedDeriv_exp_const_mul] at h

private theorem iteratedDeriv_cutoffExponential_of_lt {a b c Λ s : ℝ} (hab : a < b) (hs : s < a) (m : ℕ) :
    iteratedDeriv m (cutoffExponential a b c Λ) s = 0 := by
  have h : cutoffExponential a b c Λ =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hs] with t ht
    simp [cutoffExponential,scoreCutoff_eq_zero hab ht.le]
  rw [h.iteratedDeriv_eq m]
  simp

private theorem iteratedDeriv_cutoffExponential_of_gt {a b c Λ s : ℝ} (hab : a < b) (hs : b < s) (m : ℕ) :
    iteratedDeriv m (cutoffExponential a b c Λ) s = Λ^m*cutoffExponential a b c Λ s := by
  have h : cutoffExponential a b c Λ =ᶠ[𝓝 s] fun t => Real.exp (Λ*(t-c)) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    simp [cutoffExponential,scoreCutoff_eq_one hab ht.le]
  rw [h.iteratedDeriv_eq m,iteratedDeriv_exponential_shift,h.self_of_nhds]

theorem exists_cutoffExponential_jet_bound {a b : ℝ} (hab : a < b) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c Λ s : ℝ}, 0 ≤ Λ →
      |iteratedDeriv m (cutoffExponential a b c Λ) s| ≤
        C*(1+Λ)^m*(cutoffExponential a b c Λ s + (Icc a b).indicator (fun _ => Real.exp (Λ*(b-c))) s) := by
  have hcont := contDiff_scoreCutoff_sq a b
  have hcompact : ∀ i : ℕ, ∃ C, ∀ s ∈ Icc a b, |iteratedDeriv i (fun t => (scoreCutoff a b t)^2) s| ≤ C := by
    intro i
    simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn (hcont.continuous_iteratedDeriv i (by simp)).continuousOn
  choose c₀ hc₀ using hcompact
  let B := 1+∑ i ∈ Finset.range (m+1), max 0 (c₀ i)
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  have hBi (i : ℕ) (hi : i ≤ m) (s : ℝ) (hs : s ∈ Icc a b) :
      |iteratedDeriv i (fun t => (scoreCutoff a b t)^2) s| ≤ B := by
    refine (hc₀ i s hs).trans ((le_max_right 0 (c₀ i)).trans ?_)
    exact (Finset.single_le_sum (f := fun i => max 0 (c₀ i)) (fun _ _ => le_max_left _ _)
      (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨(2:ℝ)^m*B,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB,
    fun {c Λ s} hΛ => ?_⟩
  have hweight : 0 ≤ cutoffExponential a b c Λ s := mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  by_cases hs : s ∈ Icc a b
  · rw [indicator_of_mem hs,← Real.norm_eq_abs,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    unfold cutoffExponential
    have he : ContDiff ℝ ∞ (fun t => Real.exp (Λ*(t-c))) := by fun_prop
    refine (norm_iteratedFDeriv_mul_le hcont he s (by simp)).trans ?_
    have hnorm (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i (fun t => Real.exp (Λ*(t-c))) s‖ ≤
        (1+Λ)^m*Real.exp (Λ*(b-c)) := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_exponential_shift,Real.norm_eq_abs,
          abs_mul,abs_pow,abs_of_nonneg hΛ,abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul ((pow_le_pow_left₀ hΛ (by linarith : Λ ≤ 1+Λ) i).trans
        (pow_le_pow_right₀ (by linarith) hi)) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 _) hΛ
    calc
      _ ≤ ∑ i ∈ Finset.range (m+1), (m.choose i:ℝ)*B*((1+Λ)^m*Real.exp (Λ*(b-c))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hBi i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) s hs)
          (by positivity)) (hnorm (m-i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
      _ = (2:ℝ)^m*B*(1+Λ)^m*Real.exp (Λ*(b-c)) := by
        simp only [mul_assoc,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hweight) (by positivity)
  · rw [indicator_of_notMem hs,add_zero]
    rcases not_and_or.mp hs with ha | hb
    · rw [iteratedDeriv_cutoffExponential_of_lt hab (lt_of_not_ge ha),abs_zero]
      positivity
    · rw [iteratedDeriv_cutoffExponential_of_gt hab (lt_of_not_ge hb),abs_mul,abs_pow,abs_of_nonneg hΛ,abs_of_nonneg hweight]
      refine mul_le_mul_of_nonneg_right ?_ hweight
      exact (pow_le_pow_left₀ hΛ (by linarith) _).trans (le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB))

theorem exists_gibbsProbability_score_jet_bound {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type*} [Fintype I] {Λ : ℝ}, 0 ≤ Λ →
      ∀ (p : I → ℝ) {N : ℕ}, (Finset.univ.filter (fun i => p i ∈ Icc a b)).card ≤ N →
      (∑ i, ‖iteratedFDeriv ℝ m (fun x : I → ℝ =>
        gibbsProbability Λ c (scoreCutoff a b ∘ x) x (.inr i)) p‖) ≤ C*((1+Λ)*(1+N))^m := by
  classical
  choose C₀ hC₀ hscalar using (fun j => exists_cutoffExponential_jet_bound hab j)
  let M := 1+∑ j ∈ Finset.range (m+1), C₀ j
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => zero_le_one.trans (hC₀ j))
  obtain ⟨K,hK,hK'⟩ := exists_normalizedWeight_jet_bound m
  refine ⟨K*M^m,by positivity,fun {I} _ {Λ} hΛ p {N} hN => ?_⟩
  let f := fun (i : I) (x : I → ℝ) => cutoffExponential a b c Λ (x i)
  let D := M*(1+Λ)*(1+(N:ℝ))
  have hN₀ : 1 ≤ 1+(N:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg N)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM (by linarith)) hN₀
  have hf (i : I) : ContDiff ℝ ∞ (f i) := (cutoffExponential_contDiff a b c Λ).comp
    (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).contDiff
  have hpos (i : I) (x : I → ℝ) : 0 ≤ f i x := mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hproj (i : I) : ‖(ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa only [ContinuousLinearMap.proj_apply,one_mul] using norm_le_pi_norm x i
  have hpoint (j : ℕ) (i : I) : ‖iteratedFDeriv ℝ j (f i) p‖ ≤ |iteratedDeriv j (cutoffExponential a b c Λ) (p i)| := by
    let P : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    change ‖iteratedFDeriv ℝ j (cutoffExponential a b c Λ ∘ P) p‖ ≤ _
    rw [P.iteratedFDeriv_comp_right (cutoffExponential_contDiff a b c Λ) p (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) (hproj i))
  have hcut (x : ℝ) : (Icc a b).indicator (fun _ => Real.exp (Λ*(b-c))) x ≤
      (Icc a b).indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ Icc a b
    · simp only [indicator_of_mem hx,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hΛ (sub_nonpos.mpr hbc)
    · simp only [indicator_of_notMem hx,le_rfl]
  have hsumCut : (∑ i, (Icc a b).indicator (fun _ => Real.exp (Λ*(b-c))) (p i)) ≤ N := by
    refine (Finset.sum_le_sum fun i _ => hcut (p i)).trans ?_
    have he : (∑ i, (Icc a b).indicator (fun _ => (1:ℝ)) (p i)) =
        ((Finset.univ.filter fun i => p i ∈ Icc a b).card:ℝ) := by
      simp only [Set.indicator,Finset.sum_boole]
    rw [he]
    exact_mod_cast hN
  have hbounds (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ m) :
      (∑ i, ‖iteratedFDeriv ℝ j (f i) p‖)/(1+∑ i, f i p) ≤ D^j := by
    have hA : C₀ j ≤ M := (Finset.single_le_sum (f := C₀) (fun k _ => zero_le_one.trans (hC₀ k))
      (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one)
    have hw : 0 ≤ ∑ i, f i p := Finset.sum_nonneg (fun i _ => hpos i p)
    have hs : (∑ i, ‖iteratedFDeriv ℝ j (f i) p‖) ≤ M*(1+Λ)^j*((∑ i, f i p)+N) := by
      calc
        _ ≤ ∑ i, C₀ j*(1+Λ)^j*(f i p+(Icc a b).indicator (fun _ => Real.exp (Λ*(b-c))) (p i)) :=
          Finset.sum_le_sum fun i _ => (hpoint j i).trans (hscalar j hΛ)
        _ = C₀ j*(1+Λ)^j*((∑ i, f i p)+∑ i, (Icc a b).indicator (fun _ => Real.exp (Λ*(b-c))) (p i)) := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib]
        _ ≤ _ := by
          have hnn : 0 ≤ ∑ i, (Icc a b).indicator (fun _ => Real.exp (Λ*(b-c))) (p i) :=
            Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => Real.exp_nonneg _) _
          gcongr
    have hsum : (∑ i, f i p)+(N:ℝ) ≤ (1+N)*(1+∑ i, f i p) := by
      nlinarith only [hw, mul_nonneg (Nat.cast_nonneg N) hw]
    refine (div_le_iff₀ (by positivity : 0 < 1+∑ i, f i p)).mpr (hs.trans ?_)
    have hM' : M ≤ M^j := (pow_one M).symm.le.trans (pow_le_pow_right₀ hM hj₁)
    have hN' : (1+(N:ℝ)) ≤ (1+(N:ℝ))^j :=
      (pow_one _).symm.le.trans (pow_le_pow_right₀ hN₀ hj₁)
    calc
      _ ≤ M*(1+Λ)^j*((1+N)*(1+∑ i, f i p)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (M*(1+Λ)^j*(1+N))*(1+∑ i, f i p) := by ring
      _ ≤ _ := by
        dsimp only [D]
        rw [mul_pow,mul_pow]
        gcongr
  have h := hK' f hf hpos 1 zero_lt_one p hD hbounds
  have he (i : I) (x : I → ℝ) : gibbsProbability Λ c (scoreCutoff a b ∘ x) x (.inr i) =
      f i x/(1+∑ j, f j x) := by simp [gibbsProbability,gibbsNormalizer,gibbsRaw,Fintype.sum_sum_type,f,cutoffExponential]
  simp_rw [he]
  refine h.trans_eq ?_
  dsimp only [D]
  rw [mul_pow,mul_pow,mul_pow]
  ring

end Bost.LocallyCompact
