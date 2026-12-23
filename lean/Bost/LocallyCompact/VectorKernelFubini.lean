module

public import Bost.LocallyCompact.VectorKernelComposition

@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal Topology

namespace Bost.LocallyCompact.VectorKernelSampling

variable {X Y Z D : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

private theorem integral_row_indicator (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    {E : Set X} (hE : MeasurableSet E) (c : D) :
    (∫ᵛ x, E.indicator (fun _ => c) x ∂[rowMul; μ]) = μ E*c := by
  rw [VectorMeasure.integral_eq_setToFun]
  rw [setToFun_indicator_const _ hE (measure_ne_top _ _) _]
  rfl

theorem integral_row_simple (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (f : SimpleFunc X D) : (∫ᵛ x, f x ∂[rowMul; μ]) = ∑ a ∈ f.range, μ (f ⁻¹' {a})*a := by
  rw [VectorMeasure.integral_eq_setToFun]
  rw [setToFun_simpleFunc _ f f.integrable_of_isFiniteMeasure]
  rfl

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
private theorem norm_kernel_value_le {T : Type*} [MeasurableSpace T] (μ : VectorMeasure T D)
    {M : ℝ≥0} (hM : μ.variation univ ≤ M) (E : Set T) : ‖μ E‖ ≤ M := by
  have : IsFiniteMeasure μ.variation := ⟨hM.trans_lt ENNReal.coe_lt_top⟩
  have h : ‖μ E‖ ≤ μ.variation.real E := norm_measure_le_variation
  refine h.trans ?_
  have he := (measure_mono (subset_univ E)).trans hM
  simpa only [Measure.real,ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top he

theorem integral_row_mul_right (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (f : X → D) (hf : StronglyMeasurable f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖f x‖ ≤ M) (c : D) :
    (∫ᵛ x, f x ∂[rowMul; μ])*c = ∫ᵛ x, f x*c ∂[rowMul; μ] := by
  classical
  let F := hf.approxBounded M
  have h₀ : Tendsto (fun n => ∫ᵛ x, F n x ∂[rowMul; μ]) atTop
      (𝓝 (∫ᵛ x, f x ∂[rowMul; μ])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (F n).stronglyMeasurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hf.norm_approxBounded_le hM n))
      (ae_of_all _ fun x => hf.tendsto_approxBounded_of_norm_le (hb x))
  have h₁ : Tendsto (fun n => ∫ᵛ x, F n x*c ∂[rowMul; μ]) atTop
      (𝓝 (∫ᵛ x, f x*c ∂[rowMul; μ])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => M*‖c‖)
    (fun n => ((F n).stronglyMeasurable.mul_const c).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (hf.norm_approxBounded_le hM n x) (norm_nonneg c)))
    (ae_of_all _ fun x => (hf.tendsto_approxBounded_of_norm_le (hb x)).mul_const c)
  have hsimple (n : ℕ) (x : X) : F n x*c = ∑ a ∈ (F n).range, ((F n) ⁻¹' {a}).indicator (fun _ => a*c) x := by
    rw [Finset.sum_eq_single (F n x)]
    · simp
    · intro a _ ha
      have hh : x ∉ (F n) ⁻¹' {a} := fun hx => ha (Eq.symm hx)
      exact indicator_of_notMem hh _
    · exact fun hn => False.elim (hn (SimpleFunc.mem_range_self _ _))
  have he (n : ℕ) : (∫ᵛ x, F n x ∂[rowMul; μ])*c = ∫ᵛ x, F n x*c ∂[rowMul; μ] := by
    rw [integral_row_simple,Finset.sum_mul]
    simp_rw [hsimple]
    rw [VectorMeasure.integral_finsetSum _ (fun a _ => (integrable_const _).indicator ((F n).measurableSet_fiber a))]
    exact Finset.sum_congr rfl fun a _ => by rw [integral_row_indicator μ ((F n).measurableSet_fiber a),mul_assoc]
  exact tendsto_nhds_unique (h₀.mul_const c) (by simpa only [he] using h₁)

theorem integral_composeRow (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (K : X → VectorMeasure Y D) {M : ℝ≥0} (hM : ∀ x, (K x).variation univ ≤ M)
    (hK : ∀ E : Set Y, MeasurableSet E → StronglyMeasurable fun x => K x E)
    (f : Y → D) (hf : StronglyMeasurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C) :
    StronglyMeasurable (fun x => ∫ᵛ y, f y ∂[rowMul; K x]) ∧
      (∫ᵛ y, f y ∂[rowMul; composeRow μ K hM hK]) =
        ∫ᵛ x, (∫ᵛ y, f y ∂[rowMul; K x]) ∂[rowMul; μ] := by
  classical
  let Q := composeRow μ K hM hK
  let F := hf.approxBounded C
  let U := fun n x => ∫ᵛ y, F n y ∂[rowMul; K x]
  let U₀ := fun x => ∫ᵛ y, f y ∂[rowMul; K x]
  have : IsFiniteMeasure Q.variation := ⟨(variation_composeRow_le μ K hM hK).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _))⟩
  have hfin (x : X) : IsFiniteMeasure (K x).variation := ⟨(hM x).trans_lt ENNReal.coe_lt_top⟩
  have hUs (n : ℕ) (x : X) : U n x = ∑ a ∈ (F n).range, K x ((F n) ⁻¹' {a})*a := by
    let := hfin x
    exact integral_row_simple _ _
  have hUm (n : ℕ) : StronglyMeasurable (U n) := by
    have he : U n = ∑ a ∈ (F n).range, fun x => K x ((F n) ⁻¹' {a})*a := by
      funext x
      rw [Finset.sum_apply]
      exact hUs n x
    rw [he]
    exact Finset.stronglyMeasurable_sum (F n).range
      (fun a _ => (hK _ ((F n).measurableSet_fiber a)).mul_const a)
  have hnorm (n : ℕ) (x : X) : ‖U n x‖ ≤ C*M := by
    let := hfin x
    have h1 := VectorMeasure.norm_integral_le_of_norm_le_const (μ := K x) (B := rowMul) (f := F n)
      (ae_of_all _ (hf.norm_approxBounded_le hC n))
    have h2 : (K x).variation.real univ ≤ M := by
      simpa only [Measure.real,ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top (hM x)
    exact h1.trans (by
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left (norm_rowMul_le (D := D)) hC) h2
        (by positivity : 0 ≤ (K x).variation.real univ) (by positivity : 0 ≤ C*1)
      simpa only [mul_one] using h3)
  have hlim (x : X) : Tendsto (fun n => U n x) atTop (𝓝 (U₀ x)) := by
    let := hfin x
    exact VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (F n).stronglyMeasurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hf.norm_approxBounded_le hC n))
      (ae_of_all _ fun y => hf.tendsto_approxBounded_of_norm_le (hb y))
  have hleft : Tendsto (fun n => ∫ᵛ y, F n y ∂[rowMul; Q]) atTop
      (𝓝 (∫ᵛ y, f y ∂[rowMul; Q])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (F n).stronglyMeasurable.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hf.norm_approxBounded_le hC n))
    (ae_of_all _ fun y => hf.tendsto_approxBounded_of_norm_le (hb y))
  have hright : Tendsto (fun n => ∫ᵛ x, U n x ∂[rowMul; μ]) atTop
      (𝓝 (∫ᵛ x, U₀ x ∂[rowMul; μ])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C*M)
    (fun n => (hUm n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hnorm n)) (ae_of_all _ hlim)
  have hsimple (n : ℕ) : (∫ᵛ y, F n y ∂[rowMul; Q]) = ∫ᵛ x, U n x ∂[rowMul; μ] := by
    rw [integral_row_simple]
    simp_rw [hUs n]
    rw [VectorMeasure.integral_finsetSum _]
    · refine Finset.sum_congr rfl fun a _ => ?_
      let E := (F n) ⁻¹' {a}
      have hE : MeasurableSet E := (F n).measurableSet_fiber a
      have hm : ∀ x, ‖K x E‖ ≤ (M:ℝ) := fun x => norm_kernel_value_le (K x) (hM x) E
      exact integral_row_mul_right μ (fun x => K x E) (hK E hE) M.coe_nonneg hm a
    · intro a _
      let E := (F n) ⁻¹' {a}
      have hb' : ∀ x, ‖K x E*a‖ ≤ (M:ℝ)*‖a‖ := fun x =>
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (norm_kernel_value_le (K x) (hM x) E) (norm_nonneg _))
      exact (integrable_const ((M:ℝ)*‖a‖)).mono'
        ((hK E ((F n).measurableSet_fiber a)).mul_const a).aestronglyMeasurable (ae_of_all _ hb')
  exact ⟨stronglyMeasurable_of_tendsto atTop hUm (tendsto_pi_nhds.mpr hlim),
    tendsto_nhds_unique hleft (by simpa only [hsimple] using hright)⟩

theorem composeRow_assoc (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (K : X → VectorMeasure Y D) {M : ℝ≥0} (hM : ∀ x, (K x).variation univ ≤ M)
    (hK : ∀ E : Set Y, MeasurableSet E → StronglyMeasurable fun x => K x E)
    (L : Y → VectorMeasure Z D) {N : ℝ≥0} (hN : ∀ y, (L y).variation univ ≤ N)
    (hL : ∀ E : Set Z, MeasurableSet E → StronglyMeasurable fun y => L y E) :
    letI : IsFiniteMeasure (composeRow μ K hM hK).variation := ⟨(variation_composeRow_le μ K hM hK).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _))⟩
    ∃ (Q : X → VectorMeasure Z D) (hQ : ∀ x, (Q x).variation univ ≤ (↑(N*M) : ℝ≥0∞))
      (hQm : ∀ E : Set Z, MeasurableSet E → StronglyMeasurable fun x => Q x E),
      (∀ x E, Q x E = ∫ᵛ y, L y E ∂[rowMul; K x]) ∧
        composeRow (composeRow μ K hM hK) L hN hL = composeRow μ Q hQ hQm := by
  let T := composeRow μ K hM hK
  let : IsFiniteMeasure T.variation := ⟨(variation_composeRow_le μ K hM hK).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _))⟩
  let (x : X) : IsFiniteMeasure (K x).variation := ⟨(hM x).trans_lt ENNReal.coe_lt_top⟩
  let Q := fun x => composeRow (K x) L hN hL
  have hQ (x : X) : (Q x).variation univ ≤ (↑(N*M) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul]
    exact (variation_composeRow_le (K x) L hN hL).trans (mul_le_mul_right (hM x) _)
  have hQm (E : Set Z) (hE : MeasurableSet E) : StronglyMeasurable (fun x => Q x E) :=
    (integral_composeRow μ K hM hK (fun y => L y E) (hL E hE) N.coe_nonneg
      (fun y => norm_kernel_value_le (L y) (hN y) E)).1
  refine ⟨Q,hQ,hQm,fun x E => rfl, ?_⟩
  ext E hE
  exact (integral_composeRow μ K hM hK (fun y => L y E) (hL E hE) N.coe_nonneg
    (fun y => norm_kernel_value_le (L y) (hN y) E)).2

end Bost.LocallyCompact.VectorKernelSampling
