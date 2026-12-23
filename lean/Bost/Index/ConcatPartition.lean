module

public import Bost.Index.Paths

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.VectorMeasure Function Set
open scoped NNReal ENNReal

namespace Bost.Index.Concat

open Bost.LocallyCompact.VectorKernelSampling

variable {Y 𝒟 : Type*} [MeasurableSpace Y] [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟]

omit [MeasurableSpace Y] in
theorem eq_of_mem_part {ι : Type*} {E : ι → Set Y} (hd : Pairwise (Disjoint on E)) {y : Y}
    {i j : ι} (hi : y ∈ E i) (hj : y ∈ E j) : i = j := by
  by_contra h
  exact Set.disjoint_left.1 (hd h) hi hj

omit [MeasurableSpace Y] in
theorem hasSum_indicator_part {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {E : ι → Set Y} (hd : Pairwise (Disjoint on E)) (e : ι → α) {y : Y} {i : ι} (hi : y ∈ E i) :
    HasSum (fun j => (E j).indicator (fun _ => e j) y) (e i) := by
  have h := hasSum_single (f := fun j => (E j).indicator (fun _ => e j) y) i
    (fun j hj => indicator_of_notMem (fun hj' => hj (eq_of_mem_part hd hj' hi)) _)
  simpa [indicator_of_mem hi] using h

theorem hasSum_vint_countable {ι : Type*} [Countable ι] (μ : VectorMeasure Y 𝒟)
    [IsFiniteMeasure μ.variation] (E : ι → Set Y) (hE : ∀ i, MeasurableSet (E i))
    (hd : Pairwise (Disjoint on E)) (hcov : ∀ y, ∃ i, y ∈ E i) (c : ι → 𝒟) {M : ℝ}
    (hc : ∀ i, ‖c i‖ ≤ M) (F : Y → 𝒟) (hF : ∀ i, ∀ y ∈ E i, F y = c i) :
    HasSum (fun i => μ (E i) * c i) (∫ᵛ y, F y ∂[rowMul; μ]) := by
  have hpt : ∀ y, HasSum (fun i => (E i).indicator (fun _ => c i) y) (F y) := by
    intro y
    obtain ⟨i, hi⟩ := hcov y
    rw [hF i y hi]
    exact hasSum_indicator_part hd c hi
  have hbd : ∀ y, HasSum (fun i => (E i).indicator (fun _ => M) y) M := by
    intro y
    obtain ⟨i, hi⟩ := hcov y
    exact hasSum_indicator_part hd (fun _ => M) hi
  have h := VectorMeasure.hasSum_integral_of_dominated_convergence (μ := μ) (B := rowMul)
    (fun i y => (E i).indicator (fun _ => M) y)
    (fun i => (stronglyMeasurable_const.indicator (hE i)).aestronglyMeasurable)
    (fun i => ae_of_all _ fun y => (?_ : ‖(E i).indicator (fun _ => c i) y‖ ≤ _)) (ae_of_all _ fun y => (hbd y).summable) ?_
    (ae_of_all _ hpt)
  · have he : ∀ i, (∫ᵛ y, (E i).indicator (fun _ => c i) y ∂[rowMul; μ]) = μ (E i) * c i :=
      fun i => by rw [VectorMeasure.integral_indicator_const _ (hE i)]; rfl
    simpa only [he] using h
  · by_cases hy : y ∈ E i
    · simp only [indicator_of_mem hy]; exact hc i
    · simp [indicator_of_notMem hy]
  · have : (fun y => ∑' i, (E i).indicator (fun _ => M) y) = fun _ => M :=
      funext fun y => (hbd y).tsum_eq
    rw [this]
    exact integrable_const M

theorem hasSum_vint_part {ι : Type*} (μ : VectorMeasure Y 𝒟) [IsFiniteMeasure μ.variation]
    (E : ι → Set Y) (hE : ∀ i, MeasurableSet (E i)) (hd : Pairwise (Disjoint on E))
    (hcov : ∀ y, ∃ i, y ∈ E i) (hcnt : {i | (E i).Nonempty}.Countable) (c : ι → 𝒟) {M : ℝ}
    (hc : ∀ i, (E i).Nonempty → ‖c i‖ ≤ M) (F : Y → 𝒟) (hF : ∀ i, ∀ y ∈ E i, F y = c i) :
    HasSum (fun i => μ (E i) * c i) (∫ᵛ y, F y ∂[rowMul; μ]) := by
  have := hcnt.to_subtype
  have h := hasSum_vint_countable μ (fun i : {i | (E i).Nonempty} => E i) (fun i => hE i)
    (fun i j hij => hd (fun h => hij (Subtype.ext h))) (fun y => by
      obtain ⟨i, hi⟩ := hcov y
      exact ⟨⟨i, y, hi⟩, hi⟩) (fun i => c i) (fun i => hc i i.2) F (fun i y hy => hF i y hy)
  refine (hasSum_subtype_iff_of_support_subset ?_).1 h
  intro i hi
  by_contra hne
  have he : E i = ∅ := not_nonempty_iff_eq_empty.1 hne
  exact hi (by simp [he])

theorem hasSum_vint_label {Z : Type*} (μ : VectorMeasure Y 𝒟) [IsFiniteMeasure μ.variation]
    (Λ : Y → Z) (hc : (range Λ).Countable) (hm : ∀ z, MeasurableSet (Λ ⁻¹' {z})) (Φ : Z → 𝒟)
    {M : ℝ} (hM : ∀ y, ‖Φ (Λ y)‖ ≤ M) :
    HasSum (fun z => μ (Λ ⁻¹' {z}) * Φ z) (∫ᵛ y, Φ (Λ y) ∂[rowMul; μ]) := by
  refine hasSum_vint_part μ (fun z => Λ ⁻¹' {z}) hm ?_ (fun y => ⟨Λ y, rfl⟩) ?_ Φ (M := M) ?_ _
    (fun z y hy => by rw [show Λ y = z from hy])
  · intro z z' hzz'
    exact Set.disjoint_left.2 fun y h h' => hzz' (h.symm.trans h')
  · refine hc.mono ?_
    rintro z ⟨y, hy⟩
    exact ⟨y, hy⟩
  · rintro z ⟨y, hy⟩
    rw [← show Λ y = z from hy]
    exact hM y

omit [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟] in
theorem summable_norm_part {ι : Type*} [Countable ι] (μ : VectorMeasure Y 𝒟)
    [IsFiniteMeasure μ.variation] (E : ι → Set Y) (hE : ∀ i, MeasurableSet (E i))
    (hd : Pairwise (Disjoint on E)) : Summable fun i => ‖μ (E i)‖ := by
  have hs : Summable fun i => (μ.variation (E i)).toReal := by
    refine ENNReal.summable_toReal ?_
    rw [← measure_iUnion hd hE]
    exact measure_ne_top _ _
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => norm_measure_le_variation) hs

end Bost.Index.Concat
