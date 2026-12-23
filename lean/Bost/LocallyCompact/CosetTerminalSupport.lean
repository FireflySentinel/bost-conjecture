module

public import Bost.LocallyCompact.CosetParallelTransport
public import Bost.KDefs

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

omit [IsIsometricSMul G X] in
theorem terminalCentreScore_lipschitz (o : X) (r : ℝ)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {l : ℕ} (hl : (1/64:ℝ) ≤ δ l)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (hv : Monotone v) (x : X) (s t : ℝ) :
    let P := fun u => (avg (cdf δ l) v b u).mapDomain (· • o)
    |centreScore r (P t) x-centreScore r (P s) x| ≤ 64*Cmu 1*|t-s| := by
  dsimp only
  have hinv : (δ l)⁻¹ ≤ (64:ℝ) :=
    ((inv_le_inv₀ (hδ l) (by norm_num : 0 < (1/64:ℝ))).mpr hl).trans_eq (by norm_num)
  have hc : (δ l)⁻¹*Cmu 1*|t-s| ≤ 64*Cmu 1*|t-s| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (Cmu_nonneg 1)) (abs_nonneg _)
  cases l with
  | zero =>
    rw [cdf_zero]
    exact (centreScore_cv_lipschitz o r hb v hv heav_dist (hδ 0) x s t).trans hc
  | succ j =>
    rw [cdf_succ]
    exact (centreScore_cv_lipschitz o r hb v hv (cdf_dist' hδ j) (hδ (j+1)) x s t).trans hc

theorem terminalVector_prob_support {r : ℝ} (hr : 0 < r)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (o : X) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {l : ℕ} (hl : (1/64:ℝ) ≤ δ l)
    {ρ : ℝ} (hρ : 0 < ρ) (hsmall : (64*Cmu 1)*ρ ≤ 0.01)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (hv : Monotone v) (s : ℝ)
    (hpeak : 0.70 < cosetScoreMaximum r ((avg (cdf δ l) v b (s-1/2)).mapDomain (· • o))) :
    let π := cosetTerminalVector o r δ l ρ v b s
    (∀ x, 0 ≤ π x) ∧ (∑ᶠ x, π x) = 1 ∧
      (∀ x ∈ Function.support π, 0.57 < centreScore r ((avg (cdf δ l) v b (s-1/2)).mapDomain (· • o)) x) ∧
      ∃ x, Function.support π ⊆ ball x (4*r) ∧ (Function.support π).Finite ∧
        (Function.support π).ncard ≤ (ball x (4*r)).ncard := by
  dsimp only
  let π := cosetTerminalVector o r δ l ρ v b s
  let P := fun t => (avg (cdf δ l) v b t).mapDomain (· • o)
  let E := cdf δ l
  let x₀ := s-1/2
  let ν := timeSample ρ x₀
  let : Fact (0 < ρ) := ⟨hρ⟩
  have hP (u : ℝ) : IsProb (P u) :=
    isProb_mapDomain (· • o) (avg_prob hb (cdf_dist' hδ l) hv u)
  let F := (CosetSpatialField.terminalField (G := G) hr h₂).pullback o
  have hChart : ∃ T : Finset X, ∀ t (i : X), i ∉ T → centreSelect r (P t) i = 0 := by
    obtain ⟨T,hT⟩ := Y_labels F hb
    exact ⟨T,fun t i hi => (hT i hi E v t 0).1⟩
  obtain ⟨T,hT⟩ := hChart
  obtain ⟨S,hS⟩ := centreScore_finite_support hr (P x₀).support h₂
  obtain ⟨x,hx,_⟩ := (cosetScoreMaximum_on_chart r (P x₀) (hP x₀) (insert o S)
    ⟨o,Finset.mem_insert_self ..⟩
    (fun y hy => hS _ Subset.rfl y (fun h => hy (Finset.mem_insert_of_mem h)))).2
  have hx' : 0.70 < centreScore r (P x₀) x := hx.symm ▸ hpeak
  have hwindow : ∀ᵐ t ∂ν, ∀ y, |centreScore r (P t) y-centreScore r (P x₀) y| ≤ 0.01 := by
    filter_upwards [ae_timeSample_mem_Icc hρ x₀] with t ht
    intro y
    have h := terminalCentreScore_lipschitz o r δ hδ hl v hb hv y x₀ t
    exact (h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (mul_nonneg (by norm_num) (Cmu_nonneg 1)))).trans hsmall
  have hnon (i : X) : 0 ≤ π i := integral_nonneg fun t => centreSelect_nonneg r (P t) i
  have hsupp : Function.support π ⊆ T := by
    intro i hi
    by_contra! h
    exact hi (integral_eq_zero_of_ae (ae_of_all _ fun t => hT t i h))
  have hi (i : X) : Integrable (fun t => centreSelect r (P t) i) ν := by
    have hcont : Continuous (fun t => centreSelect r (P t) i) :=
      (Y_smooth F hb (cdf_smooth hδ l) (w := fun _ : ℝ => v) (fun _ => contDiff_const) contDiff_id i).continuous
    refine (integrable_const (1:ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (centreSelect_nonneg ..)]
    by_cases hit : i ∈ T
    · exact (Finset.single_le_sum (f := centreSelect r (P t)) (fun j _ => centreSelect_nonneg ..) hit).trans (by
        rw [← finsum_eq_sum_of_support_subset _ (fun j hj => by by_contra h; exact hj (hT t j h))]
        exact centreSelect_sum_le r (P t))
    · rw [hT t i hit]
      exact zero_le_one
  have hmass : (∑ᶠ y, π y) = 1 := by
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    change (∑ y ∈ T, ∫ t, centreSelect r (P t) y ∂ν) = 1
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    have he : (fun t => ∑ y ∈ T, centreSelect r (P t) y) =ᵐ[ν] fun _ => (1:ℝ) := by
      filter_upwards [hwindow] with t ht
      have hX : 0.69 ≤ centreScore r (P t) x := by linarith [(abs_le.mp (ht x)).1]
      rw [← finsum_eq_sum_of_support_subset _ (fun j hj => by by_contra h; exact hj (hT t j h))]
      exact centreSelect_sum_eq_one hr (P t) h₂ hX
    rw [integral_congr_ae he,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  have hscore (y : X) (hy : y ∈ Function.support π) : 0.57 < centreScore r (P x₀) y := by
    by_contra! h
    apply hy
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hwindow] with t ht
    exact centreSelect_zero (by linarith [(abs_le.mp (ht y)).2])
  have hclose : Function.support π ⊆ ball x (4*r) := by
    intro y hy
    exact mem_ball.mpr (centreScore_centres_close hr (P x₀) (hP x₀).1 (hP x₀).2
      (by linarith [hscore y hy]) (by linarith))
  exact ⟨hnon,hmass,hscore,x,hclose,(h₄ x).subset hclose,Set.ncard_le_ncard hclose (h₄ x)⟩

def terminalVectorPosition {r : ℝ} (hr : 0 < r)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (o : X) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {l : ℕ} (hl : (1/64:ℝ) ≤ δ l)
    {ρ : ℝ} (hρ : 0 < ρ) (hsmall : (64*Cmu 1)*ρ ≤ 0.01)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (hv : Monotone v) (s : ℝ)
    (hpeak : 0.70 < cosetScoreMaximum r ((avg (cdf δ l) v b (s-1/2)).mapDomain (· • o))) :
    EFin X := by
  have h := terminalVector_prob_support hr h₂ h₄ o δ hδ hl hρ hsmall v hb hv s hpeak
  exact ⟨cosetTerminalVector o r δ l ρ v b s, h.1, h.2.2.2.choose_spec.2.1, h.2.1⟩

theorem cosetTerminalVector_left (o : X) (r : ℝ) (δ : ℕ → ℝ) (l : ℕ) (ρ : ℝ)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (s : ℝ) (g : G) (x : X) :
    cosetTerminalVector o r δ l ρ v (fun i => g*b i) s (g • x) =
      cosetTerminalVector o r δ l ρ v b s x := by
  unfold cosetTerminalVector
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [avg_left hb (cdf δ l) v g t]
  change centreSelect r (((avg (cdf δ l) v b t).mapDomain (g*·)).mapDomain (· • o)) (g • x) = _
  rw [← centreSelect_smul r g ((avg (cdf δ l) v b t).mapDomain (· • o)) x]
  congr 1
  simp only [← Finsupp.mapDomain_comp,Function.comp_def,mul_smul]

omit [IsIsometricSMul G X] in
theorem cosetTerminalVector_time (o : X) (r : ℝ) (δ : ℕ → ℝ) (l : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (v : ℤ → ℝ) (b : ℤ → G) (s c : ℝ) (x : X) :
    cosetTerminalVector o r δ l ρ (fun i => v i+c) b (s+c) x =
      cosetTerminalVector o r δ l ρ v b s x := by
  unfold cosetTerminalVector
  rw [show s+c-1/2 = c+(s-1/2) by ring,← translated_timeSample_integral hρ]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [add_comm c t,avg_time (cdf δ l) v b t c]

omit [IsIsometricSMul G X] in
theorem cosetTerminalVector_shift (o : X) (r : ℝ) (δ : ℕ → ℝ) (l : ℕ) (ρ : ℝ)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (s : ℝ) (k : ℤ) (x : X) :
    cosetTerminalVector o r δ l ρ (fun i => v (i+k)) (fun i => b (i+k)) s x =
      cosetTerminalVector o r δ l ρ v b s x := by
  unfold cosetTerminalVector
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [avg_shift hb (cdf δ l) v k t]

end Bost.LocallyCompact
