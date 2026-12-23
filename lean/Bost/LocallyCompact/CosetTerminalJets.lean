module

public import Bost.LocallyCompact.CosetGibbsJets
public import Bost.LocallyCompact.CosetCentre

@[expose] public section

noncomputable section
open Set Filter Function
open scoped Classical ContDiff Topology

namespace Bost.LocallyCompact

def terminalFloor (t : ℝ) := Real.smoothTransition (2-2*t)

private theorem contDiff_terminalFloor : ContDiff ℝ ∞ terminalFloor := by
  unfold terminalFloor
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem exists_terminalFloor_derivative_bound (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s, ‖iteratedFDeriv ℝ j terminalFloor s‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1/2:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_terminalFloor.continuous_iteratedDeriv j (by simp)).continuousOn
  refine ⟨max 1 C,le_max_left _ _,fun s => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  by_cases hs : s ∈ Icc (1/2:ℝ) 1
  · exact (hC s hs).trans (le_max_right _ _)
  · rcases not_and_or.mp hs with hs | hs
    · have h : terminalFloor =ᶠ[𝓝 s] fun _ => (1:ℝ) := by
        filter_upwards [gt_mem_nhds (lt_of_not_ge hs)] with t ht
        exact Real.smoothTransition.one_of_one_le (by linarith)
      rw [h.iteratedDeriv_eq j]
      by_cases hj : j = 0
      · simp [hj]
      · simp [iteratedDeriv_const, hj, zero_le_one.trans (le_max_left _ _)]
    · have h : terminalFloor =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
        filter_upwards [lt_mem_nhds (lt_of_not_ge hs)] with t ht
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [h.iteratedDeriv_eq j]
      simp [zero_le_one.trans (le_max_left _ _)]

variable {I : Type*} [Fintype I]

def terminalScoreProbability (x : I → ℝ) (i : I) : ℝ :=
  let σ := ∑ j, (scoreCutoff 0.58 0.69 (x j))^2
  (scoreCutoff 0.58 0.69 (x i))^2/(σ+terminalFloor σ)

private theorem terminalDenominator_ge_half {s : ℝ} (hs : 0 ≤ s) : 1/2 ≤ s+terminalFloor s := by
  by_cases h : s ≤ 1/2
  · rw [terminalFloor,Real.smoothTransition.one_of_one_le (by linarith)]
    linarith
  · exact (le_of_not_ge h).trans (le_add_of_nonneg_right (Real.smoothTransition.nonneg _))

theorem contDiff_terminalScoreProbability (i : I) : ContDiff ℝ ∞ (fun x : I → ℝ => terminalScoreProbability x i) := by
  let s := fun x : I → ℝ => ∑ j, (scoreCutoff 0.58 0.69 (x j))^2
  have h (j : I) : ContDiff ℝ ∞ (fun x : I → ℝ => (scoreCutoff 0.58 0.69 (x j))^2) := by
    unfold scoreCutoff
    exact ((Real.smoothTransition.contDiff.comp ((contDiff_apply (𝕜 := ℝ) (fun _ : I => ℝ) j).sub contDiff_const |>.div_const _))).pow _
  have hs : ContDiff ℝ ∞ s := ContDiff.sum fun j _ => h j
  exact (h i).div (hs.add (contDiff_terminalFloor.comp hs)) (fun x =>
    ((by norm_num : (0:ℝ) < 1/2).trans_le (terminalDenominator_ge_half (Finset.sum_nonneg fun _ _ => sq_nonneg _))).ne')

theorem exists_terminalScoreProbability_jet_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type*} [Fintype I] (p : I → ℝ) {N : ℕ},
      (Finset.univ.filter (fun i => 0.58 ≤ p i)).card ≤ N →
      (∑ i, ‖iteratedFDeriv ℝ m (fun x : I → ℝ => terminalScoreProbability x i) p‖) ≤ C*(1+N)^m := by
  choose A hA hbound using (fun j => exists_cutoffExponential_jet_bound (by norm_num : (0.58:ℝ) < 0.69) j)
  choose E hE hFloor using exists_terminalFloor_derivative_bound
  let K := 2*(1+∑ j ∈ Finset.range (m+1), A j)
  let C₁ := 1+∑ j ∈ Finset.range (m+1), E j
  let C₂ := 2*(1+(m.factorial:ℝ)*C₁)
  have hK : 1 ≤ K := by
    unfold K
    linarith [Finset.sum_nonneg (s := Finset.range (m+1)) (fun j _ => zero_le_one.trans (hA j))]
  have hC₁ : 1 ≤ C₁ := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => zero_le_one.trans (hE j))
  have hC₂ : 1 ≤ C₂ := le_trans (by norm_num : (1:ℝ) ≤ 2) (le_mul_of_one_le_right (by norm_num)
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (zero_le_one.trans hC₁))))
  obtain ⟨B,hB,hBQ⟩ := exists_normalizedWeight_jet_bound_of_denominator m
  refine ⟨B*(C₂*K)^m,by positivity,fun {I} _ p {N} hN => ?_⟩
  let f := fun (i : I) (x : I → ℝ) => cutoffExponential 0.58 0.69 0 0 (x i)
  let s := fun x => ∑ i, f i x
  let W := fun x => s x+terminalFloor (s x)
  let D₀ := K*(1+(N:ℝ))
  let D := C₂*D₀
  have hD₀ : 1 ≤ D₀ := one_le_mul_of_one_le_of_one_le hK (le_add_of_nonneg_right (Nat.cast_nonneg N))
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hC₂ hD₀
  have hf (i : I) : ContDiff ℝ ∞ (f i) := by
    unfold f cutoffExponential scoreCutoff
    exact ((Real.smoothTransition.contDiff.comp
      ((contDiff_apply (𝕜 := ℝ) (fun _ : I => ℝ) i).sub contDiff_const |>.div_const _)).pow _).mul (by fun_prop)
  have hpos (i : I) (x : I → ℝ) : 0 ≤ f i x := mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hsp (x : I → ℝ) : 0 ≤ s x := Finset.sum_nonneg fun i _ => hpos i x
  have hw (x : I → ℝ) : 1/2 ≤ W x := terminalDenominator_ge_half (hsp x)
  have hs : ContDiff ℝ ∞ s := ContDiff.sum fun i _ => hf i
  have hW : ContDiff ℝ ∞ W := hs.add (contDiff_terminalFloor.comp hs)
  have hpoint (j : ℕ) (i : I) : ‖iteratedFDeriv ℝ j (f i) p‖ ≤
      |iteratedDeriv j (cutoffExponential 0.58 0.69 0 0) (p i)| := by
    let F := cutoffExponential 0.58 0.69 0 0
    let P : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hc : ContDiff ℝ ∞ F := by unfold F cutoffExponential scoreCutoff; fun_prop
    change ‖iteratedFDeriv ℝ j (F ∘ P) p‖ ≤ _
    rw [P.iteratedFDeriv_comp_right hc p (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hp : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by
      simpa only [P,ContinuousLinearMap.proj_apply,one_mul] using norm_le_pi_norm y i)
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hp)
  have hraw (j : ℕ) (hj : j ≤ m) : (∑ i, ‖iteratedFDeriv ℝ j (f i) p‖) ≤ D₀ := by
    have hAj : A j ≤ 1+∑ j ∈ Finset.range (m+1), A j :=
      (Finset.single_le_sum (f := A) (fun k _ => zero_le_one.trans (hA k))
        (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one)
    have hi (i : I) : ‖iteratedFDeriv ℝ j (f i) p‖ ≤
        if (0.58:ℝ) ≤ p i then 2*A j else 0 := by
      by_cases hp : (0.58:ℝ) ≤ p i
      · rw [ite_eq_left hp]
        refine (hpoint j i).trans ((hbound j (c := 0) (Λ := 0) (s := p i) le_rfl).trans ?_)
        simp only [add_zero,one_pow,zero_mul,Real.exp_zero,mul_one]
        have hS : cutoffExponential 0.58 0.69 0 0 (p i) ≤ 1 := by
          unfold cutoffExponential
          simp only [zero_mul,Real.exp_zero,mul_one]
          exact pow_le_one₀ (scoreCutoff_nonneg ..) (scoreCutoff_le_one ..)
        have hI : (Icc (0.58:ℝ) 0.69).indicator (fun _ => (1:ℝ)) (p i) ≤ 1 := by
          by_cases hi : p i ∈ Icc (0.58:ℝ) 0.69 <;> simp [hi]
        exact (mul_le_mul_of_nonneg_left (add_le_add hS hI) (zero_le_one.trans (hA j))).trans_eq (by ring)
      · rw [ite_eq_right hp]
        refine (hpoint j i).trans ?_
        have he : cutoffExponential 0.58 0.69 0 0 =ᶠ[𝓝 (p i)] fun _ => 0 := by
          filter_upwards [gt_mem_nhds (lt_of_not_ge hp)] with t ht
          simp [cutoffExponential,scoreCutoff_eq_zero (by norm_num : (0.58:ℝ) < 0.69) ht.le]
        rw [he.iteratedDeriv_eq j]
        simp
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hc : ((Finset.univ.filter fun i => (0.58:ℝ) ≤ p i).card:ℝ) ≤ N := by exact_mod_cast hN
    have hK' : 2*A j ≤ K := mul_le_mul_of_nonneg_left hAj (by norm_num)
    exact (mul_le_mul hc hK' (zero_le_one.trans (by linarith [hA j])) (Nat.cast_nonneg _)).trans
      (by dsimp only [D₀]; rw [mul_add,mul_one,mul_comm (N:ℝ) K];
          exact le_add_of_nonneg_left (zero_le_one.trans hK))
  have hp (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ m) : D₀ ≤ D₀^j :=
    (pow_one D₀).symm.le.trans (pow_le_pow_right₀ hD₀ hj₁)
  have hds (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ m) : ‖iteratedFDeriv ℝ j s p‖ ≤ D₀^j := by
    change ‖iteratedFDeriv ℝ j (fun x => ∑ i, f i x) p‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((hf i).of_le (by simp)).contDiffAt)]
    exact (norm_sum_le _ _).trans ((hraw j hj).trans (hp j hj₁ hj))
  have hden (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ m) : ‖iteratedFDeriv ℝ j W p‖ ≤ (1+(m.factorial:ℝ)*C₁)*D₀^j := by
    have he (k : ℕ) (hk : k ≤ m) : E k ≤ C₁ :=
      (Finset.single_le_sum (f := E) (fun i _ => zero_le_one.trans (hE i))
        (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one)
    have h := norm_iteratedFDeriv_comp_le (n := j) contDiff_terminalFloor hs (by simp) p
      (C := C₁) (D := D₀) (fun k hk => (hFloor k (s p)).trans (he k (hk.trans hj)))
      (fun k hk hk' => hds k hk (hk'.trans hj))
    change ‖iteratedFDeriv ℝ j (s+(terminalFloor ∘ s)) p‖ ≤ _
    rw [iteratedFDeriv_add_apply (hs.of_le (by simp : (j:ℕ∞ω) ≤ ∞)).contDiffAt
      ((contDiff_terminalFloor.comp hs).of_le (by simp : (j:ℕ∞ω) ≤ ∞)).contDiffAt]
    refine (norm_add_le _ _).trans ((add_le_add (hds j hj₁ hj) h).trans ?_)
    rw [add_mul,one_mul]
    gcongr
  have hnormZ (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ m) : ‖iteratedFDeriv ℝ j W p‖/W p ≤ D^j := by
    apply (div_le_iff₀ ((by norm_num : (0:ℝ) < 1/2).trans_le (hw p))).mpr
    refine (hden j hj₁ hj).trans ?_
    have he : C₂ ≤ C₂^j := (pow_one C₂).symm.le.trans (pow_le_pow_right₀ hC₂ hj₁)
    change _ ≤ (C₂*D₀)^j*W p
    calc
      _ = (C₂*D₀^j)*(1/2) := by unfold C₂; ring
      _ ≤ (C₂^j*D₀^j)*W p := mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity)) (hw p) (by norm_num) (by positivity)
      _ = _ := congrArg (fun x : ℝ => x * W p) (mul_pow C₂ D₀ j).symm
  have hnorm (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ m) : (∑ i, ‖iteratedFDeriv ℝ j (f i) p‖)/W p ≤ D^j := by
    have h₂ : 2 ≤ C₂ := le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_right (by positivity))
    apply (div_le_iff₀ ((by norm_num : (0:ℝ) < 1/2).trans_le (hw p))).mpr
    refine (hraw j hj).trans ((hp j hj₁ hj).trans ?_)
    change _ ≤ (C₂*D₀)^j*W p
    calc
      _ = (2*D₀^j)*(1/2) := by ring
      _ ≤ (C₂^j*D₀^j)*W p := mul_le_mul (mul_le_mul_of_nonneg_right (h₂.trans
        ((pow_one C₂).symm.le.trans (pow_le_pow_right₀ hC₂ hj₁))) (by positivity)) (hw p) (by norm_num) (by positivity)
      _ = _ := congrArg (fun x : ℝ => x * W p) (mul_pow C₂ D₀ j).symm
  have h := hBQ f hf hpos W hW (fun x => (by norm_num : (0:ℝ) < 1/2).trans_le (hw x)) p
    (le_add_of_nonneg_right (Real.smoothTransition.nonneg _)) hD hnorm hnormZ
  have he (i : I) : (fun x : I → ℝ => terminalScoreProbability x i) = fun x => f i x/W x := by
    funext x
    simp only [terminalScoreProbability,W,s,f,cutoffExponential,zero_mul,Real.exp_zero,mul_one]
  simp_rw [he]
  refine h.trans_eq ?_
  dsimp only [D,D₀]
  rw [← mul_assoc,mul_pow]
  ring

end Bost.LocallyCompact
