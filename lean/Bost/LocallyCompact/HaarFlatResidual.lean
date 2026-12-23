module

public import Bost.LocallyCompact.HaarPathKernel
public import Bost.LocallyCompact.HaarTimeSimplex

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ContDiff

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops Bost.An.Rows Bost.An.Kernel

variable {G : Type*} [Group G] {m : ℕ}

private theorem flat_logZ_zero {C : Conn G} (hC : Flat C) (b : ℤ → G) (v : ℤ → ℝ) (i j : ℤ) :
    C.logZ b i j v = 0 := by simp [Conn.logZ,Conn.theta,hC _]

theorem residualWordCoefficient_even_flat_nonempty {C : Conn G} (hC : Flat C) (x : History G)
    (v : ℤ → ℝ) {I J : Finset ℤ} (hi : ∀ i ∈ I, i < 0) (hne : I.Nonempty)
    (hj : J ⊆ Finset.Ioo 0 (m:ℤ)) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) :
    residualWordCoefficient .even C x v I J u t = 0 := by
  simp only [residualWordCoefficient,residualWordForm,hC.R_entry _ _ hi hne hj,mul_zero]

theorem residualWordCoefficient_even_flat_empty {C : Conn G} (hC : Flat C) (x : History G)
    (v : ℤ → ℝ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) :
    residualWordCoefficient .even C x v ∅ ∅ u t = if m = 1 then -deriv cut (∑ j, (t j:ℝ)) else 0 := by
  simp only [residualWordCoefficient,residualWordForm,flat_logZ_zero hC,Real.exp_zero,one_mul,hC.RJ]
  rw [show kernelTimes v t 1-kernelTimes v t 0 = len (kernelTimes v t) 0 1 from rfl]
  split_ifs with hm
  · subst m; rw [kernelTimes_length]
  · rfl

theorem residualWordCoefficient_odd_flat {C : Conn G} (hC : Flat C) (x : History G)
    (v : ℤ → ℝ) (hv : Monotone v) {I J : Finset ℤ} (hi : ∀ i ∈ I, i < 0)
    (hj : J ⊆ Finset.Ioo 0 (m:ℤ)) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal)
    (hT : (∑ j, (t j:ℝ)) ≤ 9) (hwin : ∀ j ∈ J, kernelTimes v t m-kernelTimes v t j ≤ 1) :
    residualWordCoefficient .odd C x v I J u t = 0 := by
  simp only [residualWordCoefficient,residualWordForm,hC.S_entry _ (kernelTimes_mono v hv t hT) hi hj hwin,mul_zero]

theorem integral_flatResidual_duration :
    (∫ t : Fin 1 → NNReal, -deriv cut (t 0:ℝ) ∂durationMeasure 1 9) = 1 := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have he : MeasurePreserving e volume volume := volume_preserving_piUnique _
  have hpre : orderedTimeSimplex 1 9 = e ⁻¹' Icc (0:ℝ) 9 := by
    ext t
    change (Monotone t ∧ ∀ i, t i ∈ Icc (0:ℝ) 9) ↔ t 0 ∈ Icc (0:ℝ) 9
    exact ⟨fun h => h.2 0,fun h => ⟨fun i j _ => le_of_eq (congrArg t (Subsingleton.elim i j)),
      fun i => (Subsingleton.elim (0:Fin 1) i) ▸ h⟩⟩
  have hcut : Continuous (fun t : Fin 1 → NNReal => -deriv cut (t 0:ℝ)) :=
    ((cut_smooth.continuous_deriv (by simp)).comp (NNReal.continuous_coe.comp (continuous_apply 0))).neg
  unfold durationMeasure
  rw [integral_map_of_stronglyMeasurable (measurable_durationMap 1) hcut.stronglyMeasurable,hpre]
  have hg : (∫ t in e ⁻¹' Icc (0:ℝ) 9, -deriv cut ((durationMap t 0:NNReal):ℝ) ∂volume) =
      ∫ t in e ⁻¹' Icc (0:ℝ) 9, -deriv cut (e t) ∂volume := by
    refine setIntegral_congr_fun (e.measurable measurableSet_Icc) fun t ht => ?_
    change -deriv cut ((Real.toNNReal (t 0-previousTime t 0):NNReal):ℝ) = -deriv cut (t 0)
    have hh : 0 ≤ t 0 := ht.1
    simp only [previousTime,Fin.val_zero,ite_true,sub_zero,Real.coe_toNNReal _ hh]
  rw [hg]
  have he' := he.setIntegral_preimage_emb e.measurableEmbedding (fun t : ℝ => -deriv cut t) (Icc (0:ℝ) 9)
  rw [he']
  have h : (∫ t in Icc (0:ℝ) 9, -deriv cut t) = ∫ t in Icc (0:ℝ) 3, -deriv cut t := by
    rw [← integral_indicator measurableSet_Icc,← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Icc (0:ℝ) 3
    · rw [indicator_of_mem ht,indicator_of_mem (Icc_subset_Icc_right (by norm_num) ht)]
    · rw [indicator_of_notMem ht]
      by_cases h₉ : t ∈ Icc (0:ℝ) 9
      · rw [indicator_of_mem h₉,cut_deriv_zero (Or.inr (by by_contra! hn; exact ht ⟨h₉.1,hn⟩)),neg_zero]
      · rw [indicator_of_notMem h₉]
  rw [h,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 3)]
  exact cut_integral

theorem integrable_flatResidual_duration :
    Integrable (fun t : Fin 1 → NNReal => -deriv cut (t 0:ℝ)) (durationMeasure 1 9) := by
  have hc : Continuous (fun t : Fin 1 → NNReal => -deriv cut (t 0:ℝ)) :=
    ((cut_smooth.continuous_deriv (by simp)).comp (NNReal.continuous_coe.comp (continuous_apply 0))).neg
  change Integrable _ ((volume.restrict (orderedTimeSimplex 1 9)).map durationMap)
  rw [integrable_map_measure hc.stronglyMeasurable.aestronglyMeasurable (measurable_durationMap 1).aemeasurable]
  have hcd : Continuous (fun t : Fin 1 → ℝ => durationMap t 0) := by
    simpa only [durationMap,previousTime,Fin.val_zero,ite_true,sub_zero,Function.comp_def] using
      continuous_real_toNNReal.comp (continuous_apply (0:Fin 1))
  exact (((cut_smooth.continuous_deriv (by simp)).comp (NNReal.continuous_coe.comp hcd)).neg).continuousOn.integrableOn_compact
    (isCompact_orderedTimeSimplex 1 9)

end Bost.LocallyCompact.HaarWords
