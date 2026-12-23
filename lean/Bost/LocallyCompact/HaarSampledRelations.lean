module

public import Bost.LocallyCompact.VectorKernelRestriction
public import Bost.LocallyCompact.VectorKernelMetric
public import Bost.LocallyCompact.CompactSampling

@[expose] public section

noncomputable section
open Set Function MeasureTheory MeasureTheory.VectorMeasure
open scoped NNReal ENNReal Matrix.Norms.Operator

namespace Bost.LocallyCompact.VectorKernelSampling

variable {ι X D : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
private theorem variation_restrict_sub_le (P Q : VectorMeasure X D) {E : Set X} (hE : MeasurableSet E) :
    (P.restrict E-Q.restrict E).variation univ ≤ (P-Q).variation univ := by
  rw [← VectorMeasure.restrict_sub,variation_restrict hE,Measure.restrict_apply_univ]
  exact measure_mono (subset_univ E)

omit [Fintype ι] [DecidableEq ι] [NormedAlgebra ℝ D] [CompleteSpace D] in
private theorem cellSample_restrictColumns_eq {M : ℝ≥0} (K : BoundedRows X D M)
    {E : Set X} (hE : MeasurableSet E) (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hsub : ∀ i, C i ⊆ E) (x : ι → X) :
    cellSample C x (K.restrictColumns hE).rows = cellSample C x K.rows := by
  ext i j
  change ((K.rows (x i)).restrict E) (C j) = _
  rw [VectorMeasure.restrict_apply _ hE (hC j),inter_eq_left.mpr (hsub j)]
  rfl

omit [Fintype ι] [DecidableEq ι] [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem continuous_cellSample {T : Type*} [TopologicalSpace T] {M : ℝ≥0}
    (R : T → BoundedRows X D M) (C : ι → Set X) (x : ι → X)
    (hR : ∀ i, Continuous fun t => (R t).toFiniteVariation (x i)) :
    Continuous (fun t => cellSample C x (R t).rows) := by
  apply continuous_matrix
  intro i j
  exact (FiniteVariationRow.lipschitzWith_eval (C j)).continuous.comp (hR i)

theorem norm_cellSample_compressedRelations {M ε δ : ℝ≥0} (R S : BoundedRows X D M)
    {E : Set X} (hE : MeasurableSet E) (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Disjoint on C)) (hcover : (⋃ i, C i) = E) (x : ι → X)
    (hR : ∀ y, (R.rows y).variation Eᶜ ≤ ε) (hS : ∀ y, (S.rows y).variation Eᶜ ≤ ε)
    (hcomm : ∀ y, (R.comp S).rows y = (S.comp R).rows y)
    (hsq : ∀ y, (S.comp S).rows y = (R.comp R).rows y-((R.comp R).comp R).rows y)
    (hRo : ∀ j, ∀ y ∈ C j, (R.rows y-R.rows (x j)).variation univ ≤ δ)
    (hSo : ∀ j, ∀ y ∈ C j, (S.rows y-S.rows (x j)).variation univ ≤ δ) :
    let η : ℝ≥0 := 2*M*ε+3*M^2*ε
    let r := cellSample C x R.rows
    let s := cellSample C x S.rows
    ‖r*s-s*r‖ ≤ (η:ℝ)+2*(M:ℝ)*(δ:ℝ) ∧
      ‖s^2-(r^2-r^3)‖ ≤ (η:ℝ)+2*(M:ℝ)*(δ:ℝ)+2*(M:ℝ)^2*(δ:ℝ) := by
  let r := R.restrictColumns hE
  let s := S.restrictColumns hE
  let η : ℝ≥0 := 2*M*ε+3*M^2*ε
  have hRc (i : ι) : (r.rows (x i)).restrict (⋃ j, C j) = r.rows (x i) := by
    rw [hcover]
    change ((R.rows (x i)).restrict E).restrict E = _
    rw [VectorMeasure.restrict_restrict _ hE hE,inter_self]
    rfl
  have hSc (i : ι) : (s.rows (x i)).restrict (⋃ j, C j) = s.rows (x i) := by
    rw [hcover]
    change ((S.rows (x i)).restrict E).restrict E = _
    rw [VectorMeasure.restrict_restrict _ hE hE,inter_self]
    rfl
  have hrcomp : (r.comp r).rows = ((r.comp R).restrictColumns hE).rows :=
    r.comp_restrictColumns R hE
  have hRRc (i : ι) : ((r.comp r).rows (x i)).restrict (⋃ j, C j) = (r.comp r).rows (x i) := by
    rw [hcover,hrcomp]
    change (((r.comp R).rows (x i)).restrict E).restrict E = _
    rw [VectorMeasure.restrict_restrict _ hE hE,inter_self]
    rfl
  have hro (j : ι) (y : X) (hy : y ∈ C j) : (r.rows y-r.rows (x j)).variation univ ≤ δ :=
    (variation_restrict_sub_le _ _ hE).trans (hRo j y hy)
  have hso (j : ι) (y : X) (hy : y ∈ C j) : (s.rows y-s.rows (x j)).variation univ ≤ δ :=
    (variation_restrict_sub_le _ _ hE).trans (hSo j y hy)
  have hd (y : X) := R.variation_compress_relations_le S hE hR hS hcomm hsq y
  have hbound : ((2*M*ε : ℝ≥0) : ℝ≥0∞) ≤ (η : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right (by positivity))
  have hsample := norm_cellSample_relations_supported r s C hC hdisj x hRc hSc hRRc hro hso
    (fun y => (hd y).1.trans hbound) (fun y => (hd y).2)
  have hsub (i : ι) : C i ⊆ E := by rw [← hcover]; exact subset_iUnion _ i
  rw [cellSample_restrictColumns_eq R hE C hC hsub x,cellSample_restrictColumns_eq S hE C hC hsub x] at hsample
  exact hsample

theorem exists_uniform_cellSample_relations {T P : Type*} [PseudoMetricSpace T] [PseudoMetricSpace P]
    [MetricSpace X] [BorelSpace X] {U : Set T} {E K : Set X} {M ε δ : ℝ≥0}
    (hU : IsCompact U) (hK : IsCompact K) (hE : MeasurableSet E) (hEK : E ⊆ K)
    (R S : T → BoundedRows X D M)
    (position : T × X → P) (score : T × X → ℝ)
    (hRcont : ContinuousOn (fun z : T × X => (R z.1).toFiniteVariation z.2) (U ×ˢ K))
    (hScont : ContinuousOn (fun z : T × X => (S z.1).toFiniteVariation z.2) (U ×ˢ K))
    (hpos : ContinuousOn position (U ×ˢ K)) (hq : ContinuousOn score (U ×ˢ K))
    {ηpos ηq : ℝ} (hηpos : 0 < ηpos) (hηq : 0 < ηq) (hδ : 0 < δ)
    (hR : ∀ t ∈ U, ∀ y, ((R t).rows y).variation Eᶜ ≤ ε)
    (hS : ∀ t ∈ U, ∀ y, ((S t).rows y).variation Eᶜ ≤ ε)
    (hcomm : ∀ t ∈ U, ∀ y, ((R t).comp (S t)).rows y = ((S t).comp (R t)).rows y)
    (hsq : ∀ t ∈ U, ∀ y, ((S t).comp (S t)).rows y =
      ((R t).comp (R t)).rows y-(((R t).comp (R t)).comp (R t)).rows y) :
    ∃ (n : ℕ) (C : Fin n → Set X) (x : Fin n → X),
      (∀ i, MeasurableSet (C i)) ∧ Pairwise (Disjoint on C) ∧ (⋃ i, C i) = E ∧ (∀ i, x i ∈ C i) ∧
      ∀ t ∈ U,
        (∀ i, ∀ y ∈ C i, dist (position (t,y)) (position (t,x i)) < ηpos ∧
          dist (score (t,y)) (score (t,x i)) < ηq) ∧
        let η : ℝ≥0 := 2*M*ε+3*M^2*ε
        let r := cellSample C x (R t).rows
        let s := cellSample C x (S t).rows
        ‖r*s-s*r‖ ≤ (η:ℝ)+2*(M:ℝ)*(δ:ℝ) ∧
          ‖s^2-(r^2-r^3)‖ ≤ (η:ℝ)+2*(M:ℝ)*(δ:ℝ)+2*(M:ℝ)^2*(δ:ℝ) := by
  let f (z : T × X) := (((R z.1).toFiniteVariation z.2,(S z.1).toFiniteVariation z.2),position z,score z)
  let η := min (δ:ℝ) (min ηpos ηq)
  have hη : 0 < η := lt_min (by exact_mod_cast hδ) (lt_min hηpos hηq)
  obtain ⟨n,C,x,hC,hd,hCE,hx,ho⟩ := exists_finite_cell_sampling_subset hU hK hE hEK
    (f := f) ((hRcont.prodMk hScont).prodMk (hpos.prodMk hq)) hη
  refine ⟨n,C,x,hC,hd,hCE,hx,fun t ht => ?_⟩
  have ho' (i : Fin n) (y : X) (hy : y ∈ C i) := ho t ht i y hy
  have ho'' (i : Fin n) (y : X) (hy : y ∈ C i) :
      (dist ((R t).toFiniteVariation y) ((R t).toFiniteVariation (x i)) < η ∧
        dist ((S t).toFiniteVariation y) ((S t).toFiniteVariation (x i)) < η) ∧
      dist (position (t,y)) (position (t,x i)) < η ∧ dist (score (t,y)) (score (t,x i)) < η := by
    simpa only [f,Prod.dist_eq,max_lt_iff] using ho' i y hy
  refine ⟨fun i y hy => ⟨(ho'' i y hy).2.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
    (ho'' i y hy).2.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩,?_⟩
  refine norm_cellSample_compressedRelations (R t) (S t) hE C hC hd hCE x
    (hR t ht) (hS t ht) (hcomm t ht) (hsq t ht) ?_ ?_
  · intro i y hy
    exact (FiniteVariationRow.variation_sub_le_iff_dist_le ((R t).toFiniteVariation y) ((R t).toFiniteVariation (x i)) δ).mpr
      ((ho'' i y hy).1.1.le.trans (min_le_left _ _))
  · intro i y hy
    exact (FiniteVariationRow.variation_sub_le_iff_dist_le ((S t).toFiniteVariation y) ((S t).toFiniteVariation (x i)) δ).mpr
      ((ho'' i y hy).1.2.le.trans (min_le_left _ _))

end Bost.LocallyCompact.VectorKernelSampling
