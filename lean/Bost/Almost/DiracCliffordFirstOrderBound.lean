module

public import Bost.Almost.DiracCliffordDefectBounds

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [CompleteSpace E] in
theorem compactSmooth_exists_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖f x‖ ≤ M) ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ M) := by
  obtain ⟨A,hA⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨B,hB⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support (hfc.fderiv ℝ)
  refine ⟨|A|+|B|,by positivity,fun x => ?_,fun x => ?_⟩
  · exact (hA x).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · exact (hB x).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))

omit [CompleteSpace E] in
theorem bumpConv_finset_sum {I : Type*} (S : Finset I) (φ : ContDiffBump (0 : V)) (f : I → V → E)
    (hf : ∀ i ∈ S, LocallyIntegrable (f i) volume) (x : V) :
    bumpConv φ (fun y => ∑ i ∈ S, f i y) x = ∑ i ∈ S, bumpConv φ (f i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bumpConv,convolution]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [bumpConv_add φ (hf i (Finset.mem_insert_self _ _)),ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
    exact locallyIntegrable_iff.mpr fun K hK => integrable_finsetSum _ fun j hj => (hf j (Finset.mem_insert_of_mem hj)).integrableOn_isCompact hK

theorem exists_directionalSmoothing_bound (A : V → E →L[ℝ] E)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) (hAc : HasCompactSupport A)
    (m w : V → ℝ) (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m) (hmc : HasCompactSupport m)
    (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w) (hwc : HasCompactSupport w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r (hr : 0 < r) (f : V → E),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ x v, ‖v‖ ≤ 1 →
        let φ := GraphCutoff.scaledBump (V := V) r hr
        let ψ := GraphCutoff.scaledBump (V := V) (2*r) (by positivity)
        ‖A x (fderiv ℝ (fun y => m y • bumpConv φ (fun z => w z • f z) y) x v) -
          m x • bumpConv φ (fun y => w y • A y (fderiv ℝ f y v)) x‖ ≤
          K*(bumpConv φ (fun y => ‖f y‖) x+bumpConv ψ (fun y => ‖f y‖) x) := by
  obtain ⟨B,hB,hmajor⟩ := GraphCutoff.normed_scaledBump_fderiv_majorant (V := V)
  obtain ⟨M₁,h₁,hMb,hMd⟩ := compactSmooth_exists_bounds hm hmc
  obtain ⟨M₂,h₂,hWb,hWd⟩ := compactSmooth_exists_bounds hw hwc
  obtain ⟨M₃,h₃,hAb,hAd⟩ := compactSmooth_exists_bounds hA hAc
  let M := M₁+M₂+M₃
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hM₁ : M₁ ≤ M := by dsimp [M]; linarith
  have hM₂ : M₂ ≤ M := by dsimp [M]; linarith
  have hM₃ : M₃ ≤ M := by dsimp [M]; linarith
  have hLip (x y : V) : ‖A x-A y‖ ≤ M*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hA.differentiable (by simp) x) (fun x _ => (hAd x).trans hM₃)
      convex_univ (mem_univ y) (mem_univ x)
  refine ⟨5*M^3*(B+1),by positivity,fun r hr f hf x v hv => ?_⟩
  exact directionalSmoothing_defect_bound r hr B hB (hmajor r hr) A hA m w hm hw hwc f hf M hM
    (fun y => (hMb y).trans hM₁) (fun y => (hWb y).trans hM₂)
    (fun y => (hMd y).trans hM₁) (fun y => (hWd y).trans hM₂)
    (fun y => (hAb y).trans hM₃) (fun y => (hAd y).trans hM₃) hLip x v hv

omit [CompleteSpace E] in
theorem exists_lowerSmoothing_bound (L : V → E →L[ℝ] E) (hL : Continuous L) (hLc : HasCompactSupport L)
    (m w : V → ℝ) (hm : Continuous m) (hmc : HasCompactSupport m) (hw : Continuous w) (hwc : HasCompactSupport w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : ContDiffBump (0 : V)) (f : V → E), Continuous f → ∀ x,
      ‖L x (m x • bumpConv φ (fun z => w z • f z) x) - m x • bumpConv φ (fun y => w y • L y (f y)) x‖ ≤
        K*bumpConv φ (fun y => ‖f y‖) x := by
  obtain ⟨A,hA⟩ := hm.bounded_above_of_compact_support hmc
  obtain ⟨B,hB⟩ := hw.bounded_above_of_compact_support hwc
  obtain ⟨D,hD⟩ := hL.bounded_above_of_compact_support hLc
  refine ⟨2 * |A| * |B| * |D|,by positivity,fun φ f hf x => ?_⟩
  let a := bumpConv φ (fun y => ‖f y‖) x
  have ha : 0 ≤ a := scalar_bumpConv_nonneg φ f x
  have hb : ‖bumpConv φ (fun z => w z • f z) x‖ ≤ |B| * a := by
    apply bumpConv_norm_le_mul φ hf.locallyIntegrable (hw.smul hf).locallyIntegrable |B| _ x
    intro y
    change ‖w y • f y‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hB y).trans (le_abs_self _)) (norm_nonneg _)
  have hb' : ‖bumpConv φ (fun y => w y • L y (f y)) x‖ ≤ (|B| * |D|)*a := by
    apply bumpConv_norm_le_mul φ hf.locallyIntegrable (hw.smul (hL.clm_apply hf)).locallyIntegrable _ _ x
    intro y
    change ‖w y • L y (f y)‖ ≤ _
    rw [norm_smul]
    exact (mul_le_mul ((hB y).trans (le_abs_self _)) (((L y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hD y).trans (le_abs_self _)) (norm_nonneg _))) (norm_nonneg _) (abs_nonneg _)).trans_eq (by ring)
  refine (norm_sub_le _ _).trans ?_
  have h₁ : ‖L x (m x • bumpConv φ (fun z => w z • f z) x)‖ ≤ |D| * (|A| * (|B| * a)) := by
    apply ((L x).le_opNorm _).trans
    rw [norm_smul]
    exact mul_le_mul ((hD x).trans (le_abs_self _))
      (mul_le_mul ((hA x).trans (le_abs_self _)) hb (norm_nonneg _) (abs_nonneg _)) (by positivity) (abs_nonneg _)
  have h₂ : ‖m x • bumpConv φ (fun y => w y • L y (f y)) x‖ ≤ |A| * ((|B| * |D|)*a) := by
    rw [norm_smul]
    exact mul_le_mul ((hA x).trans (le_abs_self _)) hb' (norm_nonneg _) (abs_nonneg _)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

variable {I : Type*} [Fintype I]

def firstOrderRaw (v : I → V) (A : I → V → E →L[ℝ] E) (L : V → E →L[ℝ] E) (f : V → E) (x : V) : E :=
    (∑ i, A i x (fderiv ℝ f x (v i)))+L x (f x)

theorem firstOrderSmoothing_bound (v : I → V) (hv : ∀ i, ‖v i‖ ≤ 1)
    (A : I → V → E →L[ℝ] E) (hA : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (A i))
    (hAc : ∀ i, HasCompactSupport (A i))
    (L : V → E →L[ℝ] E) (hL : Continuous L) (hLc : HasCompactSupport L)
    (m w : V → ℝ) (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m) (hmc : HasCompactSupport m)
    (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w) (hwc : HasCompactSupport w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r (hr : 0 < r) (f : V → E),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ x,
        let φ := GraphCutoff.scaledBump (V := V) r hr
        let ψ := GraphCutoff.scaledBump (V := V) (2*r) (by positivity)
        ‖firstOrderRaw v A L (fun y => m y • bumpConv φ (fun z => w z • f z) y) x -
          m x • bumpConv φ (fun y => w y • firstOrderRaw v A L f y) x‖ ≤
          K*(bumpConv φ (fun y => ‖f y‖) x+bumpConv ψ (fun y => ‖f y‖) x) := by
  classical
  choose K hK hKd using fun i => exists_directionalSmoothing_bound (A i) (hA i) (hAc i) m w hm hmc hw hwc
  obtain ⟨K₀,hK₀,hK₀d⟩ := exists_lowerSmoothing_bound L hL hLc m w hm.continuous hmc hw.continuous hwc
  refine ⟨(∑ i,K i)+K₀,add_nonneg (Finset.sum_nonneg fun i _ => hK i) hK₀,fun r hr f hf x => ?_⟩
  dsimp only
  let φ := GraphCutoff.scaledBump (V := V) r hr
  let ψ := GraphCutoff.scaledBump (V := V) (2*r) (by positivity)
  let u := fun y => m y • bumpConv φ (fun z => w z • f z) y
  let g : I → V → E := fun i y => w y • A i y (fderiv ℝ f y (v i))
  let g₀ := fun y => w y • L y (f y)
  let a := bumpConv φ (fun y => ‖f y‖) x
  let b := bumpConv ψ (fun y => ‖f y‖) x
  have hg (i : I) : Continuous (g i) := hw.continuous.smul ((hA i).continuous.clm_apply ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hg₀ : Continuous g₀ := hw.continuous.smul (hL.clm_apply hf.continuous)
  have he : (fun y => w y • firstOrderRaw v A L f y) = (fun y => (∑ i,g i y)+g₀ y) := by
    funext y
    simp only [firstOrderRaw,smul_add,Finset.smul_sum,g,g₀]
  rw [he,bumpConv_add φ (continuous_finsetSum Finset.univ fun i _ => hg i).locallyIntegrable hg₀.locallyIntegrable,
    bumpConv_finset_sum Finset.univ φ g (fun i _ => (hg i).locallyIntegrable)]
  change ‖firstOrderRaw v A L u x-m x • ((∑ i,bumpConv φ (g i) x)+bumpConv φ g₀ x)‖ ≤ _
  rw [firstOrderRaw,smul_add,Finset.smul_sum,add_sub_add_comm,← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    hKd i r hr f hf x (v i) (hv i))) (hK₀d φ f hf.continuous x)) |>.trans ?_
  rw [← Finset.sum_mul,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (scalar_bumpConv_nonneg ψ f x)) hK₀)

end Bost.Lafforgue
