module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Analytic.CPolynomial
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousAlternatingMap
open scoped ContDiff

namespace Bost.Lafforgue.CartanCalc

section Pint

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem pint_hasFDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : ℝ × P → E) (D : ℝ × P → (ℝ × P) →L[ℝ] E) (hG : Continuous G) (hD : Continuous D)
    (hGD : ∀ q, HasFDerivAt G (D q) q) (p₀ : P) :
    HasFDerivAt (fun p => ∫ t in (0 : ℝ)..1, G (t, p))
      (∫ t in (0 : ℝ)..1, (D (t, p₀)).comp (ContinuousLinearMap.inr ℝ ℝ P)) p₀ := by
  have hcont : Continuous fun q : ℝ × P => (D q).comp (ContinuousLinearMap.inr ℝ ℝ P) :=
    hD.clm_comp continuous_const
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall p₀ 1)).exists_bound_of_continuousOn
    (f := fun q : ℝ × P => (D q).comp (ContinuousLinearMap.inr ℝ ℝ P)) hcont.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => M)
    (F' := fun p t => (D (t, p)).comp (ContinuousLinearMap.inr ℝ ℝ P))
    (Metric.closedBall_mem_nhds p₀ one_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun p =>
      (hG.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · exact (hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  · exact (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · refine Eventually.of_forall fun t ht p hp => hM (t, p) ⟨?_, hp⟩
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  · exact Eventually.of_forall fun t _ p _ => (hGD (t, p)).comp p (hasFDerivAt_prodMk_right t p)

theorem pint_contDiff_nat (n : ℕ) : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : ℝ × P → E), ContDiff ℝ ∞ G →
    ContDiff ℝ n (fun p => ∫ t in (0 : ℝ)..1, G (t, p)) := by
  induction n with
  | zero =>
    intro E _ _ _ G hG
    exact contDiff_zero.mpr (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p t => G (t, p)) (hG.continuous.comp continuous_swap) 0 1)
  | succ n ih =>
    intro E _ _ _ G hG
    have hD : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (m := ∞) (by simp)
    rw [Nat.cast_add, Nat.cast_one]
    exact contDiff_succ_iff_hasFDerivAt.mpr ⟨_,
      ih (fun q => (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ ℝ P))
        (hD.clm_comp contDiff_const),
      pint_hasFDerivAt G (fderiv ℝ G) hG.continuous hD.continuous
        (fun q => ((hG.differentiable (by simp)) q).hasFDerivAt)⟩

theorem pint_contDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : ℝ × P → E) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun p => ∫ t in (0 : ℝ)..1, G (t, p)) :=
  contDiff_infty.mpr fun n => pint_contDiff_nat n G hG

omit [FiniteDimensional ℝ P] in
theorem clm_pint {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] (L : (P →L[ℝ] E) →L[ℝ] E')
    (φ : ℝ → P →L[ℝ] E) (hφ : Continuous φ) :
    L (∫ t in (0 : ℝ)..1, φ t) = ∫ t in (0 : ℝ)..1, L (φ t) :=
  (L.intervalIntegral_comp_comm (hφ.intervalIntegrable 0 1)).symm

theorem cle_pint {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E ≃L[ℝ] E') (φ : ℝ → E) :
    ∫ t in (0 : ℝ)..1, L (φ t) = L (∫ t in (0 : ℝ)..1, φ t) := by
  simp only [intervalIntegral, L.integral_comp_comm, map_sub]

end Pint

section Wint

variable {X P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {w : X → ℝ}

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem wint_integrable (hw : Continuous w) (hws : HasCompactSupport w) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : X → E) (hg : Continuous g) :
    Integrable (fun u => w u • g u) μ :=
  (hw.smul hg).integrable_of_hasCompactSupport hws.smul_right

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X]
  [FiniteDimensional ℝ P] in
theorem clm_int {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] (L : (P →L[ℝ] E) →L[ℝ] E')
    (φ : X → P →L[ℝ] E) (hφ : Integrable φ μ) :
    L (∫ u, φ u ∂μ) = ∫ u, L (φ u) ∂μ :=
  (L.integral_comp_comm hφ).symm

theorem wint_hasFDerivAt (hw : Continuous w) (hws : HasCompactSupport w) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : X × P → E) (D : X × P → P →L[ℝ] E) (hR : Continuous R) (hD : Continuous D)
    (hRD : ∀ q : X × P, HasFDerivAt (fun p => R (q.1, p)) (D q) q.2) (p₀ : P) :
    HasFDerivAt (fun p => ∫ u, w u • R (u, p) ∂μ) (∫ u, w u • D (u, p₀) ∂μ) p₀ := by
  obtain ⟨M, hM⟩ := (hws.isCompact.prod (isCompact_closedBall p₀ 1)).exists_bound_of_continuousOn
    hD.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun u => ‖w u‖ * M)
    (F' := fun p u => w u • D (u, p)) (Metric.closedBall_mem_nhds p₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun p =>
      (hw.smul (hR.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · exact wint_integrable hw hws _ (hR.comp (continuous_id.prodMk continuous_const))
  · exact (hw.smul (hD.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · refine Eventually.of_forall fun u p hp => ?_
    rw [norm_smul]
    by_cases hu : w u = 0
    · simp [hu]
    · exact mul_le_mul_of_nonneg_left (hM (u, p) ⟨subset_tsupport w hu, hp⟩) (norm_nonneg _)
  · exact (hw.norm.mul continuous_const).integrable_of_hasCompactSupport hws.norm.mul_right
  · exact Eventually.of_forall fun u p _ => (hRD (u, p)).const_smul (w u)

end Wint

section Alt

variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem cclm_comp {k : ℕ} (g : F [⋀^Fin k]→L[ℝ] G) (f₁ : E →L[ℝ] F) (f₂ : D →L[ℝ] E) :
    (g.compContinuousLinearMap f₁).compContinuousLinearMap f₂ =
      g.compContinuousLinearMap (f₁.comp f₂) := by
  ext v
  simp [Function.comp_def]

theorem cclm_id {k : ℕ} (g : F [⋀^Fin k]→L[ℝ] G) :
    g.compContinuousLinearMap (ContinuousLinearMap.id ℝ F) = g := by
  ext v
  simp

theorem cclm_zero_succ {k : ℕ} (g : F [⋀^Fin (k + 1)]→L[ℝ] G) :
    g.compContinuousLinearMap (0 : E →L[ℝ] F) = 0 := by
  ext v
  simpa [Function.comp_def] using g.map_coord_zero 0 rfl

theorem cclm_zero_zero (g : F [⋀^Fin 0]→L[ℝ] G) (f : E →L[ℝ] F) :
    g.compContinuousLinearMap f = constOfIsEmpty ℝ E (Fin 0) (g Fin.elim0) := by
  ext v
  simp only [compContinuousLinearMap_apply, constOfIsEmpty_apply]
  exact congrArg g (Subsingleton.elim _ _)

theorem contDiff_cclm {k : ℕ} [CompleteSpace G] {n : WithTop ℕ∞} {A : D → F [⋀^Fin k]→L[ℝ] G}
    {B : D → E →L[ℝ] F} (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) :
    ContDiff ℝ n (fun p => (A p).compContinuousLinearMap (B p)) := by
  have h : ContDiff ℝ n (compContinuousLinearMapCLM : (E →L[ℝ] F) →
      (F [⋀^Fin k]→L[ℝ] G) →L[ℝ] (E [⋀^Fin k]→L[ℝ] G)) :=
    (analyticOnNhd_compContinuousLinearMapCLM univ).contDiff
  exact (h.comp hB).clm_apply hA

end Alt

section Cyl

variable {W F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

noncomputable def cylL (k : ℕ) :
    ((ℝ × W) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] (W [⋀^Fin k]→L[ℝ] F) :=
  (compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ W)).comp
    ((ContinuousLinearMap.apply ℝ ((ℝ × W) [⋀^Fin k]→L[ℝ] F) ((1 : ℝ), (0 : W))).comp
      (curryLeftLI (𝕜 := ℝ) (E := ℝ × W) (F := F) (n := k)).toContinuousLinearMap)

omit [FiniteDimensional ℝ W] [CompleteSpace F] in
theorem cylL_apply (k : ℕ) (f : (ℝ × W) [⋀^Fin (k + 1)]→L[ℝ] F) :
    cylL k f = (f.curryLeft ((1 : ℝ), (0 : W))).compContinuousLinearMap
      (ContinuousLinearMap.inr ℝ ℝ W) :=
  rfl

noncomputable def cylK {k : ℕ} (α : ℝ × W → (ℝ × W) [⋀^Fin (k + 1)]→L[ℝ] F) (x : W) :
    W [⋀^Fin k]→L[ℝ] F :=
  ∫ t in (0 : ℝ)..1, cylL k (α (t, x))

theorem removeNth_succ_cons {X : Type} {n : ℕ} (i : Fin (n + 1)) (a : X) (w : Fin (n + 1) → X) :
    Fin.removeNth i.succ (Matrix.vecCons a w) = Matrix.vecCons a (Fin.removeNth i w) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Fin.removeNth]
  | succ j => simp [Fin.removeNth]

theorem sum_alt_aux {M : Type} [AddCommGroup M] {n : ℕ} (a : Fin n → M) (B : M) :
    ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • a i +
        (B + ∑ i : Fin n, (-1 : ℤ) ^ ((i.succ : Fin (n + 1)) : ℕ) • a i) = B := by
  have h : ∑ i : Fin n, (-1 : ℤ) ^ ((i.succ : Fin (n + 1)) : ℕ) • a i =
      ∑ i : Fin n, -((-1 : ℤ) ^ (i : ℕ) • a i) :=
    Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  rw [h, Finset.sum_neg_distrib]
  abel

omit [FiniteDimensional ℝ W] [CompleteSpace F] in
theorem cyl_alg (k : ℕ) (f : (ℝ × W) →L[ℝ] (ℝ × W) [⋀^Fin (k + 1)]→L[ℝ] F) :
    alternatizeUncurryFin (((cylL k).comp f).comp (ContinuousLinearMap.inr ℝ ℝ W)) +
        cylL (k + 1) (alternatizeUncurryFin f) =
      (f ((1 : ℝ), (0 : W))).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ W) := by
  ext v
  rw [ContinuousAlternatingMap.add_apply, cylL_apply, compContinuousLinearMap_apply,
    curryLeft_apply_apply, alternatizeUncurryFin_apply, alternatizeUncurryFin_apply,
    Fin.sum_univ_succ (n := k + 1)]
  simp only [ContinuousLinearMap.comp_apply, cylL_apply, compContinuousLinearMap_apply,
    curryLeft_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, pow_zero,
    one_smul, Function.comp_apply, removeNth_succ_cons, Fin.removeNth_zero]
  exact sum_alt_aux _ _

omit [FiniteDimensional ℝ W] [CompleteSpace F] in
theorem cyl_alg0 (f : (ℝ × W) →L[ℝ] (ℝ × W) [⋀^Fin 0]→L[ℝ] F) :
    cylL 0 (alternatizeUncurryFin f) =
      (f ((1 : ℝ), (0 : W))).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ W) := by
  ext v
  simp only [alternatizeUncurryFin_apply, cylL_apply, compContinuousLinearMap_apply,
    curryLeft_apply_apply, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Matrix.cons_val_zero, Fin.val_zero, pow_zero, one_smul]
  exact congrArg (f ((1 : ℝ), (0 : W))) (Subsingleton.elim (α := Fin 0 → ℝ × W) _ _)

omit [FiniteDimensional ℝ W] in
theorem cyl_ftc {m : ℕ} (α : ℝ × W → (ℝ × W) [⋀^Fin m]→L[ℝ] F) (hα : ContDiff ℝ 1 α) (x : W) :
    ∫ t in (0 : ℝ)..1, (fderiv ℝ α (t, x) ((1 : ℝ), (0 : W))).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ ℝ W) =
      (α (1, x)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ W) -
        (α (0, x)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ W) := by
  set L : ((ℝ × W) [⋀^Fin m]→L[ℝ] F) →L[ℝ] (W [⋀^Fin m]→L[ℝ] F) :=
    compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ W)
  have hc : Continuous fun t : ℝ => L (fderiv ℝ α (t, x) ((1 : ℝ), (0 : W))) :=
    L.continuous.comp (((hα.continuous_fderiv one_ne_zero).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => L (α (t, x)))
    (fun t _ => ?_) (hc.intervalIntegrable _ _)
  have h1 : HasFDerivAt α (fderiv ℝ α (t, x)) (t, x) :=
    ((hα.differentiable one_ne_zero) (t, x)).hasFDerivAt
  have h2 := (h1.comp t (hasFDerivAt_prodMk_left t x)).hasDerivAt
  exact L.hasFDerivAt.comp_hasDerivAt t h2

theorem cyl_formula {k : ℕ} (α : ℝ × W → (ℝ × W) [⋀^Fin (k + 1)]→L[ℝ] F)
    (hα : ContDiff ℝ 1 α) (x : W) :
    extDeriv (cylK α) x + cylK (extDeriv α) x =
      (α (1, x)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ W) -
        (α (0, x)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ W) := by
  have hDc : Continuous (fderiv ℝ α) := hα.continuous_fderiv one_ne_zero
  have hdiff : ∀ q, HasFDerivAt α (fderiv ℝ α q) q :=
    fun q => ((hα.differentiable one_ne_zero) q).hasFDerivAt
  have hK : HasFDerivAt (cylK α)
      (∫ t in (0 : ℝ)..1, ((cylL k).comp (fderiv ℝ α (t, x))).comp
        (ContinuousLinearMap.inr ℝ ℝ W)) x :=
    pint_hasFDerivAt (fun q => cylL k (α q)) (fun q => (cylL k).comp (fderiv ℝ α q))
      ((cylL (W := W) (F := F) k).continuous.comp hα.continuous) (continuous_const.clm_comp hDc)
      (fun q => (cylL (W := W) (F := F) k).hasFDerivAt.comp q (hdiff q)) x
  have hc1 : Continuous fun t : ℝ => ((cylL k).comp (fderiv ℝ α (t, x))).comp
      (ContinuousLinearMap.inr ℝ ℝ W) :=
    (continuous_const.clm_comp (hDc.comp (continuous_id.prodMk continuous_const))).clm_comp
      continuous_const
  have hi1 : IntervalIntegrable (fun t : ℝ => alternatizeUncurryFin
      (((cylL k).comp (fderiv ℝ α (t, x))).comp (ContinuousLinearMap.inr ℝ ℝ W))) volume 0 1 :=
    ((alternatizeUncurryFinCLM ℝ W F).continuous.comp hc1).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => cylL (k + 1) (extDeriv α (t, x))) volume 0 1 :=
    ((cylL (W := W) (F := F) (k + 1)).continuous.comp
      ((alternatizeUncurryFinCLM ℝ (ℝ × W) F).continuous.comp
        (hDc.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
  have e1 : alternatizeUncurryFin (∫ t in (0 : ℝ)..1, ((cylL k).comp (fderiv ℝ α (t, x))).comp
        (ContinuousLinearMap.inr ℝ ℝ W)) =
      ∫ t in (0 : ℝ)..1, alternatizeUncurryFin (((cylL k).comp (fderiv ℝ α (t, x))).comp
        (ContinuousLinearMap.inr ℝ ℝ W)) :=
    by
      have h := clm_pint (alternatizeUncurryFinCLM ℝ W F) _ hc1
      simpa only [alternatizeUncurryFinCLM_apply] using h
  rw [extDeriv, hK.fderiv, e1, cylK, ← intervalIntegral.integral_add hi1 hi2, ← cyl_ftc α hα x]
  congr 1
  funext t
  exact cyl_alg k (fderiv ℝ α (t, x))

omit [FiniteDimensional ℝ W] in
theorem cyl_formula0 (α : ℝ × W → (ℝ × W) [⋀^Fin 0]→L[ℝ] F) (hα : ContDiff ℝ 1 α) (x : W) :
    cylK (extDeriv α) x =
      (α (1, x)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ W) -
        (α (0, x)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ W) := by
  rw [cylK, ← cyl_ftc α hα x]
  congr 1
  funext t
  rw [extDeriv]
  exact cyl_alg0 (fderiv ℝ α (t, x))

end Cyl

end Bost.Lafforgue.CartanCalc
