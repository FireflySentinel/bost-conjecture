module

public import Bost.Lafforgue.Poincare.EquivariantFiniteInterpolation
public import Bost.Lafforgue.Poincare.EquivariantTestKernel

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

section Steps

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] {ι : Type*} [Fintype ι]

noncomputable def stepForm (A : ι → Set X) (u : ι → E) (c : ι → ℂ) (x : X) : E :=
  ∑ i,(A i).indicator (fun _ => c i • u i) x

omit [MeasurableSpace X] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem stepForm_at (A : ι → Set X) (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (u : ι → E) (c : ι → ℂ) {i : ι} {x : X} (hx : x ∈ A i) :
    stepForm A u c x = c i • u i := by
  classical
  rw [stepForm,Finset.sum_eq_single i]
  · rw [indicator_of_mem hx]
  · intro j _ hj
    exact indicator_of_notMem (fun hjx => Set.disjoint_left.1 (hA hj) hjx hx) _
  · simp

omit [MeasurableSpace X] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem stepForm_outside (A : ι → Set X) (u : ι → E) (c : ι → ℂ) {x : X}
    (hx : ∀ i, x ∉ A i) : stepForm A u c x = 0 := by
  unfold stepForm
  apply Finset.sum_eq_zero
  exact fun i _ => indicator_of_notMem (hx i) _

omit [MeasurableSpace X] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem stepForm_as_sum (A : ι → Set X) (u : ι → E) (c : ι → ℂ) :
    stepForm A u c = ∑ i,c i • (A i).indicator (fun _ => u i) := by
  funext x
  simp only [stepForm,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x ∈ A i
  · rw [indicator_of_mem h,indicator_of_mem h]
  · rw [indicator_of_notMem h,indicator_of_notMem h,smul_zero]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem stepForm_aesm (μ : Measure X) (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) (u : ι → E) (c : ι → ℂ) :
    AEStronglyMeasurable (stepForm A u c) μ := by
  rw [stepForm_as_sum]
  exact Finset.aestronglyMeasurable_sum _ fun i _ => (aestronglyMeasurable_const.indicator (hA i)).const_smul (c i)

omit [MeasurableSpace X] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem stepForm_norm_rpow_eq (A : ι → Set X) (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (u : ι → E) (hu : ∀ i, ‖u i‖ = 1) (c : ι → ℂ) {p : ℝ} (hp : 0 < p)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (x : X) :
    ‖w x • stepForm A u c x‖^p = ∑ i,(A i).indicator (fun y => (w y)^p*‖c i‖^p) x := by
  classical
  by_cases h : ∃ i, x ∈ A i
  · obtain ⟨i,hi⟩ := h
    rw [stepForm_at A hA u c hi,Finset.sum_eq_single i,indicator_of_mem hi,norm_smul,norm_smul,hu i,mul_one,
      Real.norm_of_nonneg (hw x),Real.mul_rpow (hw x) (norm_nonneg _)]
    · intro j _ hj
      exact indicator_of_notMem (fun hjx => Set.disjoint_left.1 (hA hj) hjx hi) _
    · simp
  · push Not at h
    rw [stepForm_outside A u c h,smul_zero,norm_zero,Real.zero_rpow hp.ne']
    exact (Finset.sum_eq_zero fun i _ => indicator_of_notMem (h i) _).symm

omit [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem stepForm_weighted_memLp (μ : Measure X) (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hμ : ∀ i, μ (A i) ≠ ∞) (u : ι → E) (c : ι → ℂ) (p : ℝ≥0∞) (_hp : 1 ≤ p)
    (w : X → ℝ) (hw : AEStronglyMeasurable w μ) (B : ι → ℝ) (_hB : ∀ i, 0 ≤ B i)
    (hBw : ∀ i x, x ∈ A i → |w x| ≤ B i) :
    MemLp (fun x => w x • stepForm A u c x) p μ := by
  have hf (i : ι) : MemLp (fun x => w x • (A i).indicator (fun _ => c i • u i) x) p μ := by
    have hi : MemLp ((A i).indicator (fun _ => c i • u i)) p μ :=
      memLp_indicator_const _ (hA i).nullMeasurableSet _ (Or.inr (hμ i))
    refine hi.of_le_mul (c := B i) (hw.smul (aestronglyMeasurable_const.indicator (hA i))) (.of_forall fun x => ?_)
    rw [norm_smul,Real.norm_eq_abs]
    by_cases hx : x ∈ A i
    · exact mul_le_mul_of_nonneg_right (hBw i x hx) (norm_nonneg _)
    · rw [indicator_of_notMem hx,norm_zero,mul_zero,mul_zero]
  have he : (fun x => w x • stepForm A u c x) = ∑ i,fun x => w x • (A i).indicator (fun _ => c i • u i) x := by
    funext x
    simp only [stepForm,Finset.sum_apply,Finset.smul_sum]
  rw [he]
  exact memLp_finsetSum' _ fun i _ => hf i

omit [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem stepForm_weighted_integral_bounds (μ : Measure X) (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise fun i j => Disjoint (A i) (A j)) (hμ : ∀ i, μ (A i) ≠ ∞)
    (u : ι → E) (hu : ∀ i, ‖u i‖ = 1) (c : ι → ℂ) {p : ℝ} (hp : 0 < p)
    (w : X → ℝ) (hw : AEStronglyMeasurable w μ) (hw₀ : ∀ x, 0 ≤ w x)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (_hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i x, x ∈ A i → a i ≤ w x ∧ w x ≤ b i) :
    (∑ i,(μ (A i)).toReal * ((a i)^p*‖c i‖^p)) ≤ ∫ x, ‖w x • stepForm A u c x‖^p ∂μ ∧
      (∫ x, ‖w x • stepForm A u c x‖^p ∂μ) ≤ ∑ i,(μ (A i)).toReal * ((b i)^p*‖c i‖^p) := by
  have hi (i : ι) : Integrable ((A i).indicator (fun y => (w y)^p*‖c i‖^p)) μ := by
    have hB : Integrable ((A i).indicator (fun _ => (b i)^p*‖c i‖^p)) μ :=
      (integrable_indicator_iff (hA i)).2 (integrableOn_const (hμ i))
    refine hB.mono' (((hw.aemeasurable.pow_const p).mul aemeasurable_const).aestronglyMeasurable.indicator (hA i)) (.of_forall fun x => ?_)
    by_cases hx : x ∈ A i
    · rw [indicator_of_mem hx,indicator_of_mem hx,Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw₀ x) _) (Real.rpow_nonneg (norm_nonneg _) _))]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hw₀ x) (hab i x hx).2 hp.le) (by positivity)
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,norm_zero]
  have he : (fun x => ‖w x • stepForm A u c x‖^p) = fun x => ∑ i,(A i).indicator (fun y => (w y)^p*‖c i‖^p) x :=
    funext (stepForm_norm_rpow_eq A hAd u hu c hp w hw₀)
  rw [he,integral_finsetSum _ (fun i _ => hi i)]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    have he : (∫ x, (A i).indicator (fun _ => (a i)^p*‖c i‖^p) x ∂μ) = (μ (A i)).toReal * ((a i)^p*‖c i‖^p) := integral_indicator_const _ (hA i)
    rw [← he]
    have h0 : Integrable ((A i).indicator (fun _ => (a i)^p*‖c i‖^p)) μ :=
      (integrable_indicator_iff (hA i)).2 (integrableOn_const (hμ i))
    apply integral_mono h0 (hi i)
    intro x
    by_cases hx : x ∈ A i
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (ha i) (hab i x hx).1 hp.le) (by positivity)
    · rw [indicator_of_notMem hx,indicator_of_notMem hx]
  · apply Finset.sum_le_sum
    intro i _
    have he : (∫ x, (A i).indicator (fun _ => (b i)^p*‖c i‖^p) x ∂μ) = (μ (A i)).toReal * ((b i)^p*‖c i‖^p) := integral_indicator_const _ (hA i)
    rw [← he]
    have h0 : Integrable ((A i).indicator (fun _ => (b i)^p*‖c i‖^p)) μ :=
      (integrable_indicator_iff (hA i)).2 (integrableOn_const (hμ i))
    apply integral_mono (hi i) h0
    intro x
    by_cases hx : x ∈ A i
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hw₀ x) (hab i x hx).2 hp.le) (by positivity)
    · rw [indicator_of_notMem hx,indicator_of_notMem hx]

end Steps

end Bost.Lafforgue
