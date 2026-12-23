module

public import Bost.LocallyCompact.VectorKernelFubini
public import Bost.LocallyCompact.VectorKernelSeries
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.VectorMeasure ContinuousLinearMap
open scoped ENNReal NNReal Topology

namespace Bost.LocallyCompact.VectorKernelSampling

variable {X Y D V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (B : V →L[ℝ] D →L[ℝ] V)

omit [CompleteSpace D] in
private theorem rowAction_simple (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (f : SimpleFunc X V) : (∫ᵛ x, f x ∂[B; μ]) = ∑ a ∈ f.range, B a (μ (f ⁻¹' {a})) := by
  rw [VectorMeasure.integral_eq_setToFun]
  rw [setToFun_simpleFunc _ f f.integrable_of_isFiniteMeasure]
  rfl

private theorem rowAction_mul (hB : ∀ (a b : D) (v : V), B v (a*b) = B (B v b) a)
    (μ : VectorMeasure X D) (f : X → D) (hf : Integrable f μ.variation) (v : V) :
    B v (∫ᵛ x, f x ∂[rowMul; μ]) = ∫ᵛ x, B v (f x) ∂[B; μ] := by
  rw [VectorMeasure.continuousLinearMap_apply_integral hf,VectorMeasure.integral_continuousLinearMap_comp hf]
  congr 1
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  exact hB b a v

theorem integral_composeRow_action (hBn : ‖B‖ ≤ 1)
    (hB : ∀ (a b : D) (v : V), B v (a*b) = B (B v b) a)
    (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation] (K : X → VectorMeasure Y D)
    {M : ℝ≥0} (hM : ∀ x, (K x).variation univ ≤ M)
    (hK : ∀ E : Set Y, MeasurableSet E → StronglyMeasurable fun x => K x E)
    (f : Y → V) (hf : StronglyMeasurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C) :
    StronglyMeasurable (fun x => ∫ᵛ y, f y ∂[B; K x]) ∧
      (∫ᵛ y, f y ∂[B; composeRow μ K hM hK]) =
        ∫ᵛ x, (∫ᵛ y, f y ∂[B; K x]) ∂[B; μ] := by
  classical
  let Q := composeRow μ K hM hK
  let F := hf.approxBounded C
  let U := fun n x => ∫ᵛ y, F n y ∂[B; K x]
  let U₀ := fun x => ∫ᵛ y, f y ∂[B; K x]
  let : IsFiniteMeasure Q.variation := ⟨(variation_composeRow_le μ K hM hK).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _))⟩
  let (x : X) : IsFiniteMeasure (K x).variation := ⟨(hM x).trans_lt ENNReal.coe_lt_top⟩
  have hUs (n : ℕ) (x : X) : U n x = ∑ a ∈ (F n).range, B a (K x ((F n) ⁻¹' {a})) :=
    rowAction_simple B _ _
  have hUm (n : ℕ) : StronglyMeasurable (U n) := by
    have he : U n = ∑ a ∈ (F n).range, fun x => B a (K x ((F n) ⁻¹' {a})) := by
      funext x
      rw [Finset.sum_apply]
      exact hUs n x
    rw [he]
    exact Finset.stronglyMeasurable_sum (F n).range
      (fun a _ => (B a).continuous.comp_stronglyMeasurable (hK _ ((F n).measurableSet_fiber a)))
  have hmass (x : X) : (K x).variation.real univ ≤ M := by
    simpa only [Measure.real,ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top (hM x)
  have hvalue (E : Set Y) (x : X) : ‖K x E‖ ≤ (M:ℝ) :=
    (norm_measure_le_variation (μ := K x)).trans ((measureReal_mono (subset_univ E)).trans (hmass x))
  have hnorm (n : ℕ) (x : X) : ‖U n x‖ ≤ C*M := by
    refine (VectorMeasure.norm_integral_le_of_norm_le_const (μ := K x) (B := B) (f := F n)
      (ae_of_all _ (hf.norm_approxBounded_le hC n))).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBn hC) (by positivity)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hmass x) hC)
  have hlim (ν : VectorMeasure Y D) [IsFiniteMeasure ν.variation] :
      Tendsto (fun n => ∫ᵛ y, F n y ∂[B; ν]) atTop (𝓝 (∫ᵛ y, f y ∂[B; ν])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (F n).stronglyMeasurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hf.norm_approxBounded_le hC n))
      (ae_of_all _ fun y => hf.tendsto_approxBounded_of_norm_le (hb y))
  have hright : Tendsto (fun n => ∫ᵛ x, U n x ∂[B; μ]) atTop
      (𝓝 (∫ᵛ x, U₀ x ∂[B; μ])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C*M)
      (fun n => (hUm n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hnorm n)) (ae_of_all _ fun x => hlim (K x))
  have hsimple (n : ℕ) : (∫ᵛ y, F n y ∂[B; Q]) = ∫ᵛ x, U n x ∂[B; μ] := by
    rw [rowAction_simple]
    simp_rw [hUs n]
    have hi (a : V) : Integrable (fun x => K x ((F n) ⁻¹' {a})) μ.variation :=
      (integrable_const (M:ℝ)).mono' (hK _ ((F n).measurableSet_fiber a)).aestronglyMeasurable
        (ae_of_all _ (hvalue _))
    rw [VectorMeasure.integral_finsetSum _ (fun a _ => (B a).integrable_comp (hi a))]
    exact Finset.sum_congr rfl (fun a _ => rowAction_mul B hB μ _ (hi a) a)
  exact ⟨stronglyMeasurable_of_tendsto atTop hUm (tendsto_pi_nhds.mpr fun x => hlim (K x)),
    tendsto_nhds_unique (hlim Q) (by simpa only [hsimple] using hright)⟩

theorem integral_rowSeries_action (hB : ‖B‖ ≤ 1) (K : ℕ → VectorMeasure X D) (C : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) (hK : ∀ i, (K i).variation univ ≤ ENNReal.ofReal (C i)) (hS : Summable C)
    (f : X → V) (hf : StronglyMeasurable f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖f x‖ ≤ M) :
    HasSum (fun i => ∫ᵛ x, f x ∂[B; K i]) (∫ᵛ x, f x ∂[B; rowSeries K C hC hK hS]) := by
  classical
  let Q := rowSeries K C hC hK hS
  let F := hf.approxBounded M
  let (i : ℕ) : IsFiniteMeasure (K i).variation := ⟨(hK i).trans_lt ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure Q.variation := ⟨(variation_rowSeries_le K C hC hK hS).trans_lt ENNReal.ofReal_lt_top⟩
  have hvar (i : ℕ) : (K i).variation.real univ ≤ C i := by
    simpa only [Measure.real,ENNReal.toReal_ofReal (hC i)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK i)
  have hnorm (E : Set X) (i : ℕ) : ‖K i E‖ ≤ C i :=
    (norm_measure_le_variation (μ := K i)).trans ((measureReal_mono (subset_univ E)).trans (hvar i))
  have hsimple (n : ℕ) : (∫ᵛ x, F n x ∂[B; Q]) = ∑' i, ∫ᵛ x, F n x ∂[B; K i] := by
    simp_rw [rowAction_simple]
    have hs (a : V) : Summable fun i => K i ((F n) ⁻¹' {a}) := hS.of_norm_bounded (hnorm _)
    have hs' (a : V) : Summable fun i => (B a) (K i ((F n) ⁻¹' {a})) :=
      (hs a).map (B a) (B a).continuous
    rw [Summable.tsum_finsetSum (fun a _ => hs' a)]
    exact Finset.sum_congr rfl (fun a _ => ((B a).hasSum (hs a).hasSum).tsum_eq.symm)
  have hlim (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation] :
      Tendsto (fun n => ∫ᵛ x, F n x ∂[B; μ]) atTop (𝓝 (∫ᵛ x, f x ∂[B; μ])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (F n).stronglyMeasurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hf.norm_approxBounded_le hM n))
      (ae_of_all _ fun x => hf.tendsto_approxBounded_of_norm_le (hb x))
  have hbound {g : X → V} (hg : ∀ x, ‖g x‖ ≤ M) (i : ℕ) : ‖∫ᵛ x, g x ∂[B; K i]‖ ≤ M*C i := by
    refine (VectorMeasure.norm_integral_le_of_norm_le_const (μ := K i) (B := B) (f := g)
      (ae_of_all _ hg)).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hM) (by positivity)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hvar i) hM)
  have hs : Summable fun i => ∫ᵛ x, f x ∂[B; K i] := (hS.mul_left M).of_norm_bounded (hbound hb)
  have hEq := tendsto_nhds_unique (hlim Q) (by
    simpa only [← hsimple] using tendsto_tsum_of_dominated_convergence (hS.mul_left M)
      (fun i => hlim (K i)) (Eventually.of_forall fun n i => hbound (hf.norm_approxBounded_le hM n) i))
  rw [hEq]
  exact hs.hasSum

end Bost.LocallyCompact.VectorKernelSampling
