module

public import Bost.LocallyCompact.VectorKernelActionFubini
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.VectorMeasure ContinuousLinearMap
open scoped ENNReal Topology

namespace Bost.LocallyCompact.VectorKernelSampling

variable {X D V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem integral_smul_column (B : V →L[ℝ] D →L[ℝ] V) (μ : VectorMeasure X D)
    (f : X → ℝ) (hf : Integrable f μ.variation) (v : V) :
    (∫ᵛ x, f x • v ∂[B; μ]) = B v (∫ᵛ x, f x ∂[lsmul ℝ ℝ; μ]) := by
  let C : ℝ →L[ℝ] V := (lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).flip v
  change (∫ᵛ x, C (f x) ∂[B; μ]) = _
  rw [VectorMeasure.integral_continuousLinearMap_comp hf,VectorMeasure.continuousLinearMap_apply_integral hf]
  congr 1
  apply ContinuousLinearMap.ext
  intro r
  apply ContinuousLinearMap.ext
  intro a
  change B (r • v) a = B v (r • a)
  rw [_root_.map_smul,smul_apply,_root_.map_smul]

theorem isFiniteMeasure_variation_scalarDensity (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    {w : X → ℝ} (hw : μ.Integrable w) {C : ℝ} (hC : ∀ x, ‖w x‖ ≤ C) :
    IsFiniteMeasure (μ.withDensity w (lsmul ℝ ℝ)).variation := by
  let B : ℝ →L[ℝ] D →L[ℝ] D := lsmul ℝ ℝ
  change IsFiniteMeasure (μ.withDensity w B).variation
  rw [variation_withDensity hw (fun r a => nnnorm_smul r a)]
  constructor
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal C) fun x => ?_).trans_lt ?_
  · simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hC x)
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem integral_scalarSimple (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (f : SimpleFunc X ℝ) : (∫ᵛ x, f x ∂[lsmul ℝ ℝ; μ]) = ∑ a ∈ f.range, a • μ (f ⁻¹' {a}) := by
  rw [VectorMeasure.integral_eq_setToFun]
  rw [setToFun_simpleFunc _ f f.integrable_of_isFiniteMeasure]
  rfl

theorem integral_scalarDensity (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    {w : X → ℝ} (hw : StronglyMeasurable w) {C : ℝ} (hb : ∀ x, ‖w x‖ ≤ C)
    {f : X → ℝ} (hf : StronglyMeasurable f) {M : ℝ} (hM : 0 ≤ M) (hF : ∀ x, ‖f x‖ ≤ M) :
    (∫ᵛ x, f x ∂[lsmul ℝ ℝ; μ.withDensity w (lsmul ℝ ℝ)]) =
      ∫ᵛ x, f x * w x ∂[lsmul ℝ ℝ; μ] := by
  classical
  let B : ℝ →L[ℝ] D →L[ℝ] D := lsmul ℝ ℝ
  let ν := μ.withDensity w B
  let F := hf.approxBounded M
  have hwi : μ.Integrable w := (integrable_const C).mono' hw.aestronglyMeasurable (ae_of_all _ hb)
  have : IsFiniteMeasure ν.variation := isFiniteMeasure_variation_scalarDensity μ hwi hb
  have hleft : Tendsto (fun n => ∫ᵛ x, F n x ∂[B; ν]) atTop (𝓝 (∫ᵛ x, f x ∂[B; ν])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (F n).stronglyMeasurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hf.norm_approxBounded_le hM n))
      (ae_of_all _ fun x => hf.tendsto_approxBounded_of_norm_le (hF x))
  have hright : Tendsto (fun n => ∫ᵛ x, F n x*w x ∂[B; μ]) atTop (𝓝 (∫ᵛ x, f x*w x ∂[B; μ])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => M*C)
      (fun n => ((F n).stronglyMeasurable.mul hw).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul (hf.norm_approxBounded_le hM n x) (hb x) (norm_nonneg _) hM)
      (ae_of_all _ fun x => (hf.tendsto_approxBounded_of_norm_le (hF x)).mul_const (w x))
  have he (n : ℕ) : (∫ᵛ x, F n x ∂[B; ν]) = ∫ᵛ x, F n x*w x ∂[B; μ] := by
    let E := fun a : ℝ => (F n) ⁻¹' {a}
    have hm (a : ℝ) : MeasurableSet (E a) := (F n).measurableSet_fiber a
    have hInd (x : X) : F n x*w x = ∑ a ∈ (F n).range, a • (E a).indicator w x := by
      rw [Finset.sum_eq_single (F n x)]
      · rw [indicator_of_mem (show x ∈ E (F n x) from rfl),smul_eq_mul]
      · intro a _ ha
        rw [indicator_of_notMem (show x ∉ E a from fun h => ha h.symm),smul_zero]
      · exact fun hn => False.elim (hn (SimpleFunc.mem_range_self _ _))
    change (∫ᵛ x, F n x ∂[lsmul ℝ ℝ; ν]) = _
    rw [integral_scalarSimple]
    simp_rw [hInd]
    rw [VectorMeasure.integral_finsetSum (f := fun a x => a • (E a).indicator w x) _
      (fun a _ => (hwi.indicator (hm a)).smul a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [VectorMeasure.integral_fun_smul,VectorMeasure.integral_indicator (hm a),VectorMeasure.withDensity_apply hwi]
  exact tendsto_nhds_unique hleft (by simpa only [he] using hright)

omit [CompleteSpace D] [CompleteSpace V] in
theorem isFiniteMeasure_variation_mapRange (L : D →L[ℝ] V) (μ : VectorMeasure X D)
    [IsFiniteMeasure μ.variation] : IsFiniteMeasure (μ.mapRange (L : D →+ V) L.continuous).variation := by
  let ν := μ.mapRange (L : D →+ V) L.continuous
  have h : ν.variation ≤ ‖L‖₊ • μ.variation := by
    apply variation_le_of_forall_enorm_le
    intro E _
    change ‖L (μ E)‖ₑ ≤ _
    rw [Measure.smul_apply,Measure.nnreal_smul_coe_apply]
    calc ‖L (μ E)‖ₑ ≤ ‖L‖ₑ * ‖μ E‖ₑ := L.le_opENorm (μ E)
      _ ≤ ‖L‖ₑ * μ.variation E := by gcongr; exact enorm_measure_le_variation _ _
      _ = _ := by rw [enorm_eq_nnnorm]
  exact isFiniteMeasure_of_le _ h

theorem integral_mapRange_scalar (L : D →L[ℝ] V) (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    {f : X → ℝ} (hf : StronglyMeasurable f) {M : ℝ} (hM : 0 ≤ M) (hF : ∀ x, ‖f x‖ ≤ M) :
    (∫ᵛ x, f x ∂[lsmul ℝ ℝ; μ.mapRange (L : D →+ V) L.continuous]) =
      L (∫ᵛ x, f x ∂[lsmul ℝ ℝ; μ]) := by
  let ν := μ.mapRange (L : D →+ V) L.continuous
  have : IsFiniteMeasure ν.variation := isFiniteMeasure_variation_mapRange L μ
  let F := hf.approxBounded M
  have hleft : Tendsto (fun n => ∫ᵛ x, F n x ∂[lsmul ℝ ℝ; ν]) atTop (𝓝 (∫ᵛ x, f x ∂[lsmul ℝ ℝ; ν])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (F n).stronglyMeasurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hf.norm_approxBounded_le hM n))
      (ae_of_all _ fun x => hf.tendsto_approxBounded_of_norm_le (hF x))
  have hright : Tendsto (fun n => ∫ᵛ x, F n x ∂[lsmul ℝ ℝ; μ]) atTop (𝓝 (∫ᵛ x, f x ∂[lsmul ℝ ℝ; μ])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (F n).stronglyMeasurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hf.norm_approxBounded_le hM n))
      (ae_of_all _ fun x => hf.tendsto_approxBounded_of_norm_le (hF x))
  have he (n : ℕ) : (∫ᵛ x, F n x ∂[lsmul ℝ ℝ; ν]) = L (∫ᵛ x, F n x ∂[lsmul ℝ ℝ; μ]) := by
    rw [integral_scalarSimple, integral_scalarSimple, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [_root_.map_smul]
    rfl
  have h2 : Tendsto (fun n => ∫ᵛ x, F n x ∂[lsmul ℝ ℝ; ν]) atTop
      (𝓝 (L (∫ᵛ x, f x ∂[lsmul ℝ ℝ; μ]))) := by
    simp only [he]
    exact (L.continuous.tendsto _).comp hright
  exact tendsto_nhds_unique hleft h2

omit [NormedSpace ℝ D] [CompleteSpace D] in
theorem isFiniteMeasure_variation_sub (μ ν : VectorMeasure X D)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] : IsFiniteMeasure (μ-ν).variation := by
  constructor
  refine (Measure.le_iff'.mp variation_sub_le univ).trans_lt ?_
  rw [Measure.add_apply]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,measure_lt_top _ _⟩

end Bost.LocallyCompact.VectorKernelSampling
