module

public import Bost.Almost.DiracCliffordSmoothingBounds

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem directionalSmoothing_defect_bound (r : ℝ) (hr : 0 < r)
    (B : ℝ) (hB : 0 ≤ B)
    (hmajor : ∀ z : V, ‖z‖ * ‖fderiv ℝ ((GraphCutoff.scaledBump (V := V) r hr).normed volume) z‖ ≤
        B * (GraphCutoff.scaledBump (V := V) (2*r) (by positivity)).normed volume z)
    (A : V → E →L[ℝ] E) (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (m w : V → ℝ) (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m)
    (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w) (hwc : HasCompactSupport w)
    (f : V → E) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (M : ℝ) (hM : 0 ≤ M) (hMb : ∀ y, |m y| ≤ M) (hWb : ∀ y, |w y| ≤ M)
    (hMd : ∀ y, ‖fderiv ℝ m y‖ ≤ M) (hWd : ∀ y, ‖fderiv ℝ w y‖ ≤ M)
    (hAb : ∀ y, ‖A y‖ ≤ M) (hAd : ∀ y, ‖fderiv ℝ A y‖ ≤ M)
    (hLip : ∀ x y, ‖A x-A y‖ ≤ M*‖x-y‖)
    (x v : V) (hv : ‖v‖ ≤ 1) :
    let φ := GraphCutoff.scaledBump (V := V) r hr
    let ψ := GraphCutoff.scaledBump (V := V) (2*r) (by positivity)
    ‖A x (fderiv ℝ (fun y => m y • bumpConv φ (fun z => w z • f z) y) x v) -
      m x • bumpConv φ (fun y => w y • A y (fderiv ℝ f y v)) x‖ ≤
        5*M^3*(B+1)*(bumpConv φ (fun y => ‖f y‖) x+bumpConv ψ (fun y => ‖f y‖) x) := by
  dsimp only
  let φ := GraphCutoff.scaledBump (V := V) r hr
  let ψ := GraphCutoff.scaledBump (V := V) (2*r) (by positivity)
  let g := fun y => w y • f y
  let a := bumpConv φ (fun y => ‖f y‖) x
  let b := bumpConv ψ (fun y => ‖f y‖) x
  have ha : 0 ≤ a := scalar_bumpConv_nonneg φ f x
  have hb : 0 ≤ b := scalar_bumpConv_nonneg ψ f x
  have hg : LocallyIntegrable g volume := (hw.continuous.smul hf.continuous).locallyIntegrable
  have hAg : LocallyIntegrable (fun y => A y (g y)) volume :=
    (hA.continuous.clm_apply (hw.continuous.smul hf.continuous)).locallyIntegrable
  have hgb (y : V) : ‖g y‖ ≤ M*‖f y‖ := by
    dsimp only [g]
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hWb y) (norm_nonneg _)
  have hgφ := bumpConv_norm_le_mul φ hf.continuous.locallyIntegrable hg M hgb x
  have hgφ' := scalar_bumpConv_norm_le φ hf.continuous.locallyIntegrable hg M hgb x
  have hgψ' := scalar_bumpConv_norm_le ψ hf.continuous.locallyIntegrable hg M hgb x
  have hD (F : V → E →L[ℝ] E) (hF : ∀ y, ‖fderiv ℝ F y‖ ≤ M) (y : V) : ‖fderiv ℝ F y v‖ ≤ M :=
    ((fderiv ℝ F y).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (hF y))
  have hDM (F : V → ℝ) (hF : ∀ y, ‖fderiv ℝ F y‖ ≤ M) (y : V) : |fderiv ℝ F y v| ≤ M :=
    ((fderiv ℝ F y).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (hF y))
  have h₁ : ‖(fderiv ℝ m x v) • A x (bumpConv φ g x)‖ ≤ M^3*a := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ M*(M*(M*a)) := mul_le_mul (hDM m hMd x)
        (((A x).le_opNorm _).trans (mul_le_mul (hAb x) hgφ (norm_nonneg _) hM)) (norm_nonneg _) hM
      _ = _ := by ring
  have hc := bumpConv_commutator_deriv_bound r hr B hmajor A hA M hM hAd hLip hg hAg x v
  have h₂ : ‖m x • fderiv ℝ (fun y => A y (bumpConv φ g y)-bumpConv φ (fun z => A z (g z)) y) x v‖ ≤ M^3*(a+B*b) := by
    rw [norm_smul,Real.norm_eq_abs]
    have h₀ : ‖fderiv ℝ (fun y => A y (bumpConv φ g y)-bumpConv φ (fun z => A z (g z)) y) x v‖ ≤
      M*(M*a)+M*B*(M*b) := by
      refine hc.trans ?_
      exact add_le_add (mul_le_mul (mul_le_of_le_one_right hM hv) hgφ' (scalar_bumpConv_nonneg φ g x) hM)
        (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM hv) hB) hgψ'
          (scalar_bumpConv_nonneg ψ g x) (by positivity))
    exact (mul_le_mul (hMb x) h₀ (norm_nonneg _) hM).trans_eq (by ring)
  have h₃ : ‖m x • (fderiv ℝ A x v) (bumpConv φ g x)‖ ≤ M^3*a := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (hMb x) (((fderiv ℝ A x v).le_opNorm _).trans
      (mul_le_mul (hD A hAd x) hgφ (norm_nonneg _) hM)) (norm_nonneg _) hM).trans_eq (by ring)
  let k := fun y => (fderiv ℝ w y v) • A y (f y)+w y • (fderiv ℝ A y v) (f y)
  have hk : Continuous k := (((hw.continuous_fderiv (by simp)).clm_apply continuous_const).smul
      (hA.continuous.clm_apply hf.continuous)).add
      (hw.continuous.smul (((hA.continuous_fderiv (by simp)).clm_apply continuous_const).clm_apply hf.continuous))
  have hkb (y : V) : ‖k y‖ ≤ (2*M^2)*‖f y‖ := by
    dsimp only [k]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ M*(M*‖f y‖)+M*(M*‖f y‖) := add_le_add
        (mul_le_mul (hDM w hWd y) (((A y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hAb y) (norm_nonneg _))) (norm_nonneg _) hM)
        (mul_le_mul (hWb y) (((fderiv ℝ A y v).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hD A hAd y) (norm_nonneg _))) (norm_nonneg _) hM)
      _ = _ := by ring
  have h₄ : ‖m x • bumpConv φ k x‖ ≤ 2*M^3*a := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (hMb x) (bumpConv_norm_le_mul φ hf.continuous.locallyIntegrable hk.locallyIntegrable _ hkb x)
      (norm_nonneg _) hM).trans_eq (by ring)
  rw [directionalSmoothing_defect φ A hA m w hm hw hwc f hf x v]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans ?_)
  have h₀ : 0 ≤ M^3 := by positivity
  nlinarith [mul_nonneg h₀ (mul_nonneg hB ha),mul_nonneg h₀ (mul_nonneg hB hb),mul_nonneg h₀ hb]

end Bost.Lafforgue
