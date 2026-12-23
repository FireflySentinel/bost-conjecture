module

public import Bost.LocallyCompact.CosetLayerGain
public import Bost.LocallyCompact.CosetTransportEnergy
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ProbabilityTheory ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

theorem integral_timeCentreChain_cons (o : ℝ) {d : ℝ} (hd : 0 < d)
    (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e) (f : ℝ → ℝ)
    (hf : Integrable f (timeCentreChain o (d::ds))) :
    (∫ w, ∫ u, f u ∂timeSample d w ∂timeCentreChain o ds) = ∫ u, f u ∂timeCentreChain o (d::ds) := by
  let : Fact (0 < d) := ⟨hd⟩
  let σ := timeCentreChain o ds
  let : IsProbabilityMeasure σ := timeCentreChain_probability o ds hds
  change (∫ w, ∫ u, f u ∂timeSample d w ∂σ) = ∫ u, f u ∂(timeSampleKernel d ∘ₘ σ)
  change Integrable f (timeSampleKernel d ∘ₘ σ) at hf
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  simpa only [Kernel.const_apply,timeSampleKernel_apply] using (ProbabilityTheory.Kernel.integral_comp hf).symm

def futureScales (δ : ℕ → ℝ) (ρ : ℝ) (l j : ℕ) : List ℝ :=
  (List.range' (j+1) (l-j)).map δ ++ [ρ]

theorem futureScales_step (δ : ℕ → ℝ) (ρ : ℝ) {l j : ℕ} (hj : j < l) :
    futureScales δ ρ l j = δ (j+1) :: futureScales δ ρ l (j+1) := by
  unfold futureScales
  rw [show l-j = (l-(j+1))+1 by omega,List.range'_succ]
  simp only [List.map_cons,List.cons_append]

theorem futureScales_last (δ : ℕ → ℝ) (ρ : ℝ) (l : ℕ) :
    futureScales δ ρ l l = [ρ] := by simp [futureScales]

theorem futureScales_pos (δ : ℕ → ℝ) (ρ : ℝ) (l j : ℕ) (hδ : ∀ j, 0 < δ j) (hρ : 0 < ρ) :
    ∀ t ∈ futureScales δ ρ l j, 0 < t := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
    exact hδ k
  · simpa only [List.mem_singleton.mp ht] using hρ

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

def cosetLayerPotential (o : X) (r : ℝ) (δ : ℕ → ℝ) (ρ : ℝ) (l j : ℕ)
    (v : ℤ → ℝ) (b : ℤ → G) (s : ℝ) : ℝ :=
  ∫ u, max 0 (cosetScoreMaximum r ((avg (cdf δ j) v b (s+u)).mapDomain (· • o))-0.80)
    ∂timeCentreChain (-1/2) (futureScales δ ρ l j)

theorem futureScales_sum (δ : ℕ → ℝ) (ρ : ℝ) {l j : ℕ} (hj : j ≤ l) :
    (futureScales δ ρ l j).sum = ρ+(∑ i ∈ Finset.range (l+1), δ i)-(∑ i ∈ Finset.range (j+1), δ i) := by
  by_cases h : j < l
  · rw [futureScales_step δ ρ h,List.sum_cons,futureScales_sum δ ρ (Nat.succ_le_of_lt h),
      Finset.sum_range_succ (n := j+1)]
    ring
  · have hjl : j = l := le_antisymm hj (le_of_not_gt h)
    subst j
    simp only [futureScales_last,List.sum_cons,List.sum_nil,add_zero,add_sub_cancel_right]
termination_by l-j

theorem futureScales_window {δ : ℕ → ℝ} {ρ : ℝ} {l j : ℕ} (hj : j < l)
    (hδ : ∀ i, 0 < δ i) (htotal : ρ+(∑ i ∈ Finset.range (l+1), δ i) < 1/8) :
    (futureScales δ ρ l (j+1)).sum+δ (j+1) ≤ 1/4 := by
  rw [futureScales_sum δ ρ (Nat.succ_le_of_lt hj),Finset.sum_range_succ (n := j+1)]
  have hn : 0 ≤ ∑ i ∈ Finset.range (j+1), δ i := Finset.sum_nonneg (fun i _ => (hδ i).le)
  linarith

theorem cdf_window {δ : ℕ → ℝ} {ρ : ℝ} {l j : ℕ} (hj : j ≤ l)
    (hδ : ∀ i, 0 < δ i) (hρ : 0 < ρ)
    (htotal : ρ+(∑ i ∈ Finset.range (l+1), δ i) < 1/8) :
    (∑ i ∈ Finset.range (j+1), δ i) < 1/8 := by
  have hle : (∑ i ∈ Finset.range (j+1), δ i) ≤ ∑ i ∈ Finset.range (l+1), δ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega)) (fun i _ _ => (hδ i).le)
  linarith

def cosetIntermediateConnection {r : ℝ} (hr : 0 < r) (Λ : ℕ → ℝ) (hΛ : ∀ j, 0 < Λ j)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {ρ : ℝ} (hρ : 0 < ρ) {l : ℕ}
    (htotal : ρ+(∑ i ∈ Finset.range (l+1), δ i) < 1/8) (j : Fin l) : Conn G :=
  sampledLayerConnection ((CosetSpatialField.intermediateField (G := G) hr (hΛ j) h₂ h₄ h₆).pullback o)
    (cosetSpatialPair r) (cosetSpatialPair_smul r) (hδ (j+1)) (futureScales δ ρ l (j+1))
    (futureScales_pos δ ρ l (j+1) hδ hρ) (futureScales_window j.isLt hδ htotal)
    (cdf δ j) (cdf_smooth hδ j) (cdf_dist' hδ j) (cdf_window j.isLt.le hδ hρ htotal)

end Bost.LocallyCompact
