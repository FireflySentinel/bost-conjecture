module

public import Bost.LocallyCompact.VectorKernelCellSampling

@[expose] public section

noncomputable section
open Set Function MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Bost.LocallyCompact.VectorKernelSampling

variable {ι X D : Type*} [Fintype ι] [MeasurableSpace X]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

structure BoundedRows (X D : Type*) [MeasurableSpace X] [NormedRing D] (M : ℝ≥0) where
  rows : X → VectorMeasure X D
  mass : ∀ x, (rows x).variation univ ≤ M
  measurable_eval : ∀ E : Set X, MeasurableSet E → StronglyMeasurable fun x => rows x E

namespace BoundedRows

variable {M N : ℝ≥0}

def comp (K : BoundedRows X D M) (L : BoundedRows X D N) : BoundedRows X D (N*M) := by
  letI (y : X) : IsFiniteMeasure (K.rows y).variation := ⟨(K.mass y).trans_lt ENNReal.coe_lt_top⟩
  refine ⟨fun y => composeRow (K.rows y) L.rows L.mass L.measurable_eval,?_ ,?_⟩
  · intro y
    rw [ENNReal.coe_mul]
    exact (variation_composeRow_le (K.rows y) L.rows L.mass L.measurable_eval).trans (mul_le_mul_right (K.mass y) _)
  · intro E hE
    let : IsFiniteMeasure (0 : VectorMeasure X D).variation := by
      rw [variation_zero]
      infer_instance
    have hnorm (y : X) : ‖L.rows y E‖ ≤ (N:ℝ) := by
      have : IsFiniteMeasure (L.rows y).variation := ⟨(L.mass y).trans_lt ENNReal.coe_lt_top⟩
      refine (norm_measure_le_variation (μ := L.rows y)).trans ?_
      simpa only [Measure.real,ENNReal.coe_toReal] using
        ENNReal.toReal_mono ENNReal.coe_ne_top ((measure_mono (subset_univ E)).trans (L.mass y))
    exact (integral_composeRow (0 : VectorMeasure X D) K.rows K.mass K.measurable_eval
      (fun y => L.rows y E) (L.measurable_eval E hE) N.coe_nonneg hnorm).1

theorem norm_cellSample_comp (K : BoundedRows X D M) (L : BoundedRows X D N)
    (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i)) (hdisj : Pairwise (Disjoint on C))
    (hcover : (⋃ i, C i) = univ) (x : ι → X) {δ : ℝ≥0}
    (hδ : ∀ j, ∀ y ∈ C j, (L.rows y-L.rows (x j)).variation univ ≤ δ) :
    ‖cellSample C x (K.comp L).rows-cellSample C x K.rows*cellSample C x L.rows‖ ≤ (M:ℝ)*(δ:ℝ) :=
  norm_cellSample_compose_sub C hC hdisj hcover x K.rows L.rows K.mass L.mass L.measurable_eval hδ

theorem norm_cellSample_comp_supported (K : BoundedRows X D M) (L : BoundedRows X D N)
    (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i)) (hdisj : Pairwise (Disjoint on C)) (x : ι → X)
    (hcover : ∀ i, (K.rows (x i)).restrict (⋃ j, C j) = K.rows (x i)) {δ : ℝ≥0}
    (hδ : ∀ j, ∀ y ∈ C j, (L.rows y-L.rows (x j)).variation univ ≤ δ) :
    ‖cellSample C x (K.comp L).rows-cellSample C x K.rows*cellSample C x L.rows‖ ≤ (M:ℝ)*(δ:ℝ) :=
  norm_cellSample_compose_sub_supported C hC hdisj x K.rows L.rows hcover K.mass L.mass L.measurable_eval hδ

end BoundedRows

theorem norm_cellSample_relations_supported [DecidableEq ι] {M δ η : ℝ≥0} (R S : BoundedRows X D M)
    (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i)) (hdisj : Pairwise (Disjoint on C))
    (x : ι → X)
    (hRc : ∀ i, (R.rows (x i)).restrict (⋃ j, C j) = R.rows (x i))
    (hSc : ∀ i, (S.rows (x i)).restrict (⋃ j, C j) = S.rows (x i))
    (hRRc : ∀ i, ((R.comp R).rows (x i)).restrict (⋃ j, C j) = (R.comp R).rows (x i))
    (hR : ∀ j, ∀ y ∈ C j, (R.rows y-R.rows (x j)).variation univ ≤ δ)
    (hS : ∀ j, ∀ y ∈ C j, (S.rows y-S.rows (x j)).variation univ ≤ δ)
    (hcomm : ∀ y, ((R.comp S).rows y-(S.comp R).rows y).variation univ ≤ η)
    (hsq : ∀ y, ((S.comp S).rows y-((R.comp R).rows y-((R.comp R).comp R).rows y)).variation univ ≤ η) :
    let r := cellSample C x R.rows
    let s := cellSample C x S.rows
    ‖r*s-s*r‖ ≤ (η:ℝ)+2*(M:ℝ)*(δ:ℝ) ∧
      ‖s^2-(r^2-r^3)‖ ≤ (η:ℝ)+2*(M:ℝ)*(δ:ℝ)+2*(M:ℝ)^2*(δ:ℝ) := by
  dsimp only
  let r := cellSample C x R.rows
  let s := cellSample C x S.rows
  let rr := cellSample C x (R.comp R).rows
  let rs := cellSample C x (R.comp S).rows
  let sr := cellSample C x (S.comp R).rows
  let ss := cellSample C x (S.comp S).rows
  let rrr := cellSample C x ((R.comp R).comp R).rows
  have hrc : ‖rs-sr‖ ≤ (η:ℝ) := by
    have h := norm_cellSample_le C hC hdisj x (fun y => (R.comp S).rows y-(S.comp R).rows y)
      (fun i => hcomm (x i))
    rw [cellSample_sub] at h
    exact h
  have hsc : ‖ss-(rr-rrr)‖ ≤ (η:ℝ) := by
    have h := norm_cellSample_le C hC hdisj x (fun y => (S.comp S).rows y-
      ((R.comp R).rows y-((R.comp R).comp R).rows y)) (fun i => hsq (x i))
    simp only [cellSample_sub] at h
    exact h
  have hr := norm_cellSample_le C hC hdisj x R.rows (fun i => R.mass (x i))
  have hrr := R.norm_cellSample_comp_supported R C hC hdisj x hRc hR
  have hrs := R.norm_cellSample_comp_supported S C hC hdisj x hRc hS
  have hsr := S.norm_cellSample_comp_supported R C hC hdisj x hSc hR
  have hss := S.norm_cellSample_comp_supported S C hC hdisj x hSc hS
  have hh := (R.comp R).norm_cellSample_comp_supported R C hC hdisj x hRRc hR
  have hrrr : ‖rrr-r*r*r‖ ≤ 2*(M:ℝ)^2*(δ:ℝ) := by
    calc
      _ ≤ ‖rrr-rr*r‖+‖(rr-r*r)*r‖ := by
        rw [show rrr-r*r*r = (rrr-rr*r)+(rr-r*r)*r by noncomm_ring]
        exact norm_add_le _ _
      _ ≤ (↑(M*M):ℝ)*(δ:ℝ)+((M:ℝ)*(δ:ℝ))*(M:ℝ) :=
        add_le_add hh ((norm_mul_le _ _).trans (mul_le_mul hrr hr (norm_nonneg _) (by positivity)))
      _ = _ := by push_cast; ring
  constructor
  · change ‖r*s-s*r‖ ≤ _
    rw [show r*s-s*r = (rs-sr)+(sr-s*r)-(rs-r*s) by noncomm_ring]
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hrc hsr)) hrs)).trans_eq (by ring)
  · change ‖s^2-(r^2-r^3)‖ ≤ _
    rw [pow_two s,pow_succ r 2,pow_two r]
    rw [show s*s-(r*r-r*r*r) = (ss-(rr-rrr)) + (rr-r*r) - (rrr-r*r*r) - (ss-s*s) by noncomm_ring]
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hsc hrr)) hrrr)) hss)).trans_eq (by ring)

theorem norm_cellSample_relations [DecidableEq ι] {M δ η : ℝ≥0} (R S : BoundedRows X D M)
    (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i)) (hdisj : Pairwise (Disjoint on C))
    (hcover : (⋃ i, C i) = univ) (x : ι → X)
    (hR : ∀ j, ∀ y ∈ C j, (R.rows y-R.rows (x j)).variation univ ≤ δ)
    (hS : ∀ j, ∀ y ∈ C j, (S.rows y-S.rows (x j)).variation univ ≤ δ)
    (hcomm : ∀ y, ((R.comp S).rows y-(S.comp R).rows y).variation univ ≤ η)
    (hsq : ∀ y, ((S.comp S).rows y-((R.comp R).rows y-((R.comp R).comp R).rows y)).variation univ ≤ η) :
    let r := cellSample C x R.rows
    let s := cellSample C x S.rows
    ‖r*s-s*r‖ ≤ (η:ℝ)+2*(M:ℝ)*(δ:ℝ) ∧
      ‖s^2-(r^2-r^3)‖ ≤ (η:ℝ)+2*(M:ℝ)*(δ:ℝ)+2*(M:ℝ)^2*(δ:ℝ) :=
  norm_cellSample_relations_supported R S C hC hdisj x
    (fun _ => by rw [hcover, VectorMeasure.restrict_univ])
    (fun _ => by rw [hcover, VectorMeasure.restrict_univ])
    (fun _ => by rw [hcover, VectorMeasure.restrict_univ]) hR hS hcomm hsq

end Bost.LocallyCompact.VectorKernelSampling
