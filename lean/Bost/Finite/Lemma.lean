module

public import Bost.Finite.Flatten

@[expose] public section

noncomputable section
open Set Function MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Bost.Finite

open Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling

local notation "I" => Set.Icc (0:ℝ) 1

section Lemma

variable {ι Ω D : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

theorem sampleBounds_of_partition {M ε δ : ℝ≥0} (R S : I → BoundedRows Ω D M) {E : Set Ω}
    (hE : MeasurableSet E) (P : CellPartition Ω E ι) (par : Ω → ZMod 2)
    (hpar : ∀ j, ∀ y ∈ P.C j, par y = par (P.x j))
    (hgR : ∀ t y A, MeasurableSet A → (∀ y' ∈ A, par y' ≠ par y) → (R t).rows y A = 0)
    (hgS : ∀ t y A, MeasurableSet A → (∀ y' ∈ A, par y' = par y) → (S t).rows y A = 0)
    (hcomm : ∀ t y, ((R t).comp (S t)).rows y = ((S t).comp (R t)).rows y)
    (hsq : ∀ t y, ((S t).comp (S t)).rows y =
      ((R t).comp (R t)).rows y-(((R t).comp (R t)).comp (R t)).rows y)
    (htR : ∀ t y, ((R t).rows y).variation Eᶜ ≤ ε) (htS : ∀ t y, ((S t).rows y).variation Eᶜ ≤ ε)
    (hoR : ∀ t j, ∀ y ∈ P.C j, ((R t).rows y-(R t).rows (P.x j)).variation univ ≤ δ)
    (hoS : ∀ t j, ∀ y ∈ P.C j, ((S t).rows y-(S t).rows (P.x j)).variation univ ≤ δ)
    (hcR : ∀ i, Continuous fun t => (R t).toFiniteVariation (P.x i))
    (hcS : ∀ i, Continuous fun t => (S t).toFiniteVariation (P.x i))
    (w : Ω → ℝ) (hwm : Measurable w)
    (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∀ y, w y ≤ 1) (hwc : ∀ j, ∀ y ∈ P.C j, w y = w (P.x j))
    (hwpar : ∀ y, w y ≠ 0 → par y = 0) (i0 : ι) (hwo : w (P.x i0) = 1)
    (β : VectorMeasure Ω D) (hR0 : ∀ y, (R ⟨0, by norm_num⟩).rows y = w y • β)
    (hS0 : ∀ y, (S ⟨0, by norm_num⟩).rows y = 0)
    (p : D) (hpβ : ∀ A, p*β A = β A) (hint : ∫ᵛ y, w y • (1:D) ∂[rowMul; β] = p)
    (hOne : ‖(1:D)‖ ≤ 1) {η : ℝ}
    (hβ : (β.variation Eᶜ).toReal ≤ η)
    (hη : ((2*M*ε+3*M^2*ε : ℝ≥0):ℝ)+2*(M:ℝ)*(δ:ℝ)+2*(M:ℝ)^2*(δ:ℝ) ≤ η) :
    ∃ r s : C(I, Matrix ι ι D),
      (∀ t, r t = cellSample P.C P.x (R t).rows) ∧ (∀ t, s t = cellSample P.C P.x (S t).rows) ∧
      SampleBounds (parityProj (par ∘ P.x) 0) (parityProj (par ∘ P.x) 1) r s
        (startJ (D := D) w P.x) (startC (D := D) i0) (startC (D := D) i0 * r ⟨0, by norm_num⟩)
        (unitMatrix p) M η := by
  have hpo : par (P.x i0) = 0 := hwpar _ (by rw [hwo]; exact one_ne_zero)
  obtain ⟨r, s, hr, hs, hgr, hnr, hns, hcm, hsqr⟩ :=
    exists_sampled R S hE P par hpar hgR hgS hcomm hsq htR htS hoR hoS hcR hcS
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    start_structure (R ⟨0, by norm_num⟩) (S ⟨0, by norm_num⟩) P par w hwm hw0 hw1 hwc hwpar i0
      hwo hpo β hR0 hS0 p hpβ hint hOne
  have hM : 0 ≤ (M:ℝ)*(δ:ℝ) := by positivity
  have hM2 : 0 ≤ (M:ℝ)^2*(δ:ℝ) := by positivity
  have hg := parityProj_grading (D := D) hOne (par ∘ P.x) ⟨8, le_refl 8⟩
  refine ⟨r, s, hr, hs, ?_⟩
  exact {
    ee := hg.ee
    ff := hg.ff
    ef := hg.ef
    fe := hg.fe
    total := hg.total
    ne := norm_parityProj_le hOne _ 0
    nf := norm_parityProj_le hOne _ 1
    graded := hgr
    normR := hnr
    normS := hns
    comm := fun t => (hcm t).trans (by linarith)
    sq := fun t => (hsqr t).trans hη
    start := by rw [hs]; exact h0
    read := h1
    factor := by rw [hr]; exact h2
    reads := rfl
    image := by rw [hr]; exact h3
    flat := by rw [hr]; exact h4.trans hβ
    nJ := h5
    nC := h6
    eJ := h7
    Cf := h8 }

end Lemma

end Bost.Finite
