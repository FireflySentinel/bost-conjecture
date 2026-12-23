module

public import Bost.LocallyCompact.CosetCurvatureKernel
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace Bost.LocallyCompact

open Bost.An.Cn

theorem timeSampleKernel_comp_volume {d : ℝ} (hd : 0 < d) :
    timeSampleKernel d ∘ₘ (volume : Measure ℝ) = volume := by
  ext E hE
  rw [Measure.bind_apply hE (timeSampleKernel d).aemeasurable]
  simp only [timeSampleKernel_apply,moll,withDensity_apply _ hE]
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (mo d (p.1-p.2)) :=
    ((mo_cont d).measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  rw [lintegral_lintegral_swap (f := fun w v => ENNReal.ofReal (mo d (w-v)))
    (μ := volume) (ν := volume.restrict E) hm.aemeasurable]
  have hmass (v : ℝ) : (∫⁻ w, ENNReal.ofReal (mo d (w-v))) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((mo_integrable hd).comp_sub_right v)
      (ae_of_all _ fun w => mo_nonneg hd _),integral_sub_right_eq_self,mo_int hd,ENNReal.ofReal_one]
  simp_rw [hmass]
  simp

theorem timeSampleKernel_preserves_bound {d : ℝ} (hd : 0 < d) (σ : Measure ℝ) (C : ℝ≥0∞)
    (hσ : σ ≤ C • (volume : Measure ℝ)) : timeSampleKernel d ∘ₘ σ ≤ C • (volume : Measure ℝ) := by
  have h := timeSampleKernel_comp_volume hd
  rw [← h, ← Measure.comp_smul]
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [Measure.bind_apply hE (timeSampleKernel d).aemeasurable,
    Measure.bind_apply hE (timeSampleKernel d).aemeasurable]
  exact lintegral_mono' hσ le_rfl

theorem timeSample_bound {d C : ℝ} (w : ℝ) (hC : ∀ x, mo d x ≤ C) :
    timeSample d w ≤ ENNReal.ofReal C • (volume : Measure ℝ) := by
  refine Measure.le_iff.mpr fun E hE => ?_
  change ((volume : Measure ℝ).withDensity fun v => ENNReal.ofReal (mo d (w-v))) E ≤ _
  rw [withDensity_apply _ hE,Measure.smul_apply,smul_eq_mul]
  exact (lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hC (w-u))).trans_eq (by simp)

theorem timeCentreChain_bound (midpoint : ℝ) (ds : List ℝ) (hds : ∀ d ∈ ds, 0 < d)
    (ρ C : ℝ) (hC : ∀ x, mo ρ x ≤ C) :
    timeCentreChain midpoint (ds ++ [ρ]) ≤ ENNReal.ofReal C • (volume : Measure ℝ) := by
  induction ds with
  | nil =>
    have he : timeCentreChain midpoint [ρ] = timeSample ρ midpoint := by
      ext E hE
      change (timeSampleKernel ρ ∘ₘ Measure.dirac midpoint) E = timeSample ρ midpoint E
      rw [Measure.bind_apply hE (timeSampleKernel ρ).aemeasurable,
        lintegral_dirac' _ ((timeSampleKernel ρ).measurable_coe hE),timeSampleKernel_apply]
    simpa only [List.nil_append,he] using timeSample_bound midpoint hC
  | cons d ds ih =>
    exact timeSampleKernel_preserves_bound (hds d (List.mem_cons_self ..)) _ _
      (ih fun e he => hds e (List.mem_cons_of_mem d he))

theorem integral_mo_le_of_measure_le {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (σ : Measure ℝ)
    (hσ : σ ≤ ENNReal.ofReal C • (volume : Measure ℝ)) (u : ℝ) :
    (∫ w, mo d (w-u) ∂σ) ≤ C := by
  have hi := ((mo_integrable hd).comp_sub_right u).smul_measure (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top
  have hm := integral_mono_measure hσ (ae_of_all _ fun w => mo_nonneg hd (w-u)) hi
  rw [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul,
    integral_sub_right_eq_self (μ := volume) (mo d) u,mo_int hd,mul_one] at hm
  exact hm

theorem abs_sampledTimeWeight_le {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (σ : Measure ℝ)
    (hbound : σ ≤ ENNReal.ofReal C • (volume : Measure ℝ)) (z : ℝ × ℝ) :
    |sampledTimeWeight d σ z| ≤ C := by
  let : Fact (0 < d) := ⟨hd⟩
  have hi : Integrable (fun w => mo d (w-z.2)) σ :=
    (((mo_integrable hd).comp_sub_right z.2).smul_measure ENNReal.ofReal_ne_top).mono_measure hbound
  exact (abs_connectionTimeKernel_le σ (timeSample d) (mo d) (mo_nonneg hd) z.2 z.1 hi
    (aestronglyMeasurable_sampledTimeIntegrand hd σ z.2 z.1)).trans
    (integral_mo_le_of_measure_le hd hC σ hbound z.2)

theorem sampledTimeWeight_sq_le {d a b C : ℝ} (hd : 0 < d) (hab : a ≤ b) (hC : 0 ≤ C)
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (hσ : ∀ᵐ w ∂σ, w ∈ Icc a b)
    (hbound : σ ≤ ENNReal.ofReal C • (volume : Measure ℝ)) :
    (∫ z : ℝ × ℝ, (sampledTimeWeight d σ z)^2) ≤ C^2*(4*d)*(b-a+2*d) := by
  let : Fact (0 < d) := ⟨hd⟩
  let F := fun z : ℝ × ℝ => (connectionTimeKernel σ (timeSample d) (mo d) z.1 z.2)^2
  have hF : Integrable F := by
    rw [Measure.volume_eq_prod]
    have h := (sampledTimeWeight_integrable hd σ hσ).2
    rw [Measure.volume_eq_prod] at h
    simpa only [F,sampledTimeWeight,Function.comp_def,Prod.fst_swap,Prod.snd_swap] using h.swap
  have hl : (∫ z : ℝ × ℝ, (sampledTimeWeight d σ z)^2) = ∫ z, F z := by
    simp only [Measure.volume_eq_prod]
    exact integral_prod_swap (μ := volume) (ν := volume) F
  rw [hl]
  refine integral_connectionTimeKernel_sq_le σ (timeSample d) (mo d) (mo_nonneg hd)
    hd.le hab hC (fun _ ht => mo_zero hd ht.le) hσ (ae_timeSample_mem_Icc hd)
    (fun u => (((mo_integrable hd).comp_sub_right u).smul_measure ENNReal.ofReal_ne_top).mono_measure hbound)
    (aestronglyMeasurable_sampledTimeIntegrand hd σ) (integral_mo_le_of_measure_le hd hC σ hbound) hF

theorem weightedSampledTimeKernel_bound {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {d a b C : ℝ} (hd : 0 < d) (hab : a ≤ b) (hC : 0 ≤ C) (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (hσ : ∀ᵐ w ∂σ, w ∈ Icc a b) (hbound : σ ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (M : I → I → ℝ) (Y : ℝ → I → ℝ) (hM : ∀ i j, |M i j| ≤ 1)
    (hY : ∀ t i, 0 ≤ Y t i) (hYm : ∀ i, Measurable (fun t => Y t i))
    {D : ℝ} (hD : 0 ≤ D) (hmass : ∀ t, ∑ i, Y t i ≤ D) :
    let K := weightedTimeKernel (sampledTimeWeight d σ) M Y
    MemLp K 2 ((Sheet.vol I).prod (Sheet.vol I)) ∧
      (∫ z, (K z)^2 ∂(Sheet.vol I).prod (Sheet.vol I)) ≤ D^2*(C^2*(4*d)*(b-a+2*d)) := by
  obtain ⟨hi,h⟩ := weightedTimeKernel_memLp (sampledTimeWeight d σ) M Y (measurable_sampledTimeWeight hd σ)
    (sampledTimeWeight_integrable hd σ hσ).2 hM hY hYm hD hmass
  exact ⟨hi,h.trans (mul_le_mul_of_nonneg_left (sampledTimeWeight_sq_le hd hab hC σ hσ hbound) (sq_nonneg _))⟩

end Bost.LocallyCompact
