module

public import Bost.LocallyCompact.CosetTimeKernel
public import Bost.LocallyCompact.CosetLayerForm
public import Bost.LocallyCompact.CosetLayerConnection
public import Bost.An.Conn.Mollified
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff ProbabilityTheory

namespace Bost.LocallyCompact

open Bost.An.Cn

abbrev timeSample (d w : ℝ) : Measure ℝ := moll d w

theorem integral_timeSample {d : ℝ} (hd : 0 < d) (w : ℝ) (g : ℝ → ℝ) :
    (∫ v, g v ∂timeSample d w) = ∫ v, mo d (w-v)*g v := by rw [moll_integral hd,cv_eq]

instance timeSample_probability {d : ℝ} [Fact (0 < d)] (w : ℝ) : IsProbabilityMeasure (timeSample d w) :=
  moll_prob Fact.out w

theorem ae_timeSample_mem_Icc {d : ℝ} (hd : 0 < d) (w : ℝ) :
    ∀ᵐ v ∂timeSample d w, v ∈ Icc (w-d) (w+d) := by
  rw [ae_iff]
  change (volume.withDensity fun v => ENNReal.ofReal (mo d (w-v))) (Icc (w-d) (w+d))ᶜ = 0
  rw [withDensity_apply _ measurableSet_Icc.compl]
  apply setLIntegral_eq_zero measurableSet_Icc.compl
  intro v hv
  change ENNReal.ofReal (mo d (w-v)) = 0
  have hfar : d ≤ |w-v| := by
    rcases not_and_or.mp hv with h | h
    · exact (by linarith [lt_of_not_ge h] : d ≤ w-v).trans (le_abs_self _)
    · exact (by linarith [lt_of_not_ge h] : d ≤ -(w-v)).trans (neg_le_abs _)
  rw [mo_zero hd hfar, ENNReal.ofReal_zero]

def timeSampleKernel (d : ℝ) : Kernel ℝ ℝ :=
  (Kernel.const ℝ volume).withDensity (fun w v => ENNReal.ofReal (mo d (w-v)))

@[simp] theorem timeSampleKernel_apply (d w : ℝ) : timeSampleKernel d w = timeSample d w := by
  unfold timeSampleKernel timeSample moll
  rw [Kernel.withDensity_apply (Kernel.const ℝ volume), Kernel.const_apply]
  exact ((mo_cont d).measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal

instance timeSampleKernel_markov {d : ℝ} [Fact (0 < d)] : IsMarkovKernel (timeSampleKernel d) :=
  ⟨fun w => by rw [timeSampleKernel_apply]; infer_instance⟩

def timeCentreChain (midpoint : ℝ) : List ℝ → Measure ℝ
  | [] => Measure.dirac midpoint
  | d::ds => timeSampleKernel d ∘ₘ timeCentreChain midpoint ds

theorem timeCentreChain_probability (midpoint : ℝ) (ds : List ℝ) (hds : ∀ d ∈ ds, 0 < d) :
    IsProbabilityMeasure (timeCentreChain midpoint ds) := by
  induction ds with
  | nil => exact Measure.dirac.isProbabilityMeasure
  | cons d ds ih =>
    let : Fact (0 < d) := ⟨hds d (List.mem_cons_self ..)⟩
    let : IsProbabilityMeasure (timeCentreChain midpoint ds) := ih (fun e he => hds e (List.mem_cons_of_mem _ he))
    change IsProbabilityMeasure (timeSampleKernel d ∘ₘ timeCentreChain midpoint ds)
    infer_instance

theorem ae_timeCentreChain_mem_Icc (midpoint : ℝ) (ds : List ℝ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ᵐ w ∂timeCentreChain midpoint ds, w ∈ Icc (midpoint-ds.sum) (midpoint+ds.sum) := by
  induction ds with
  | nil => simp [timeCentreChain,ae_dirac_eq]
  | cons d ds ih =>
    have hd := hds d (List.mem_cons_self ..)
    let : IsProbabilityMeasure (timeCentreChain midpoint ds) :=
      timeCentreChain_probability midpoint ds (fun e he => hds e (List.mem_cons_of_mem _ he))
    let : Fact (0 < d) := ⟨hd⟩
    rw [timeCentreChain]
    apply Measure.ae_comp_of_ae_ae measurableSet_Icc
    filter_upwards [ih (fun e he => hds e (List.mem_cons_of_mem _ he))] with w hw
    rw [timeSampleKernel_apply]
    filter_upwards [ae_timeSample_mem_Icc hd w] with v hv
    exact ⟨by simp only [List.sum_cons]; linarith [hw.1,hv.1],
      by simp only [List.sum_cons]; linarith [hw.2,hv.2]⟩

def sampledTimeWeight (d : ℝ) (σ : Measure ℝ) (z : ℝ × ℝ) : ℝ :=
  connectionTimeKernel σ (timeSample d) (mo d) z.2 z.1

theorem measurable_orientedInterval_comp {S : Type*} [MeasurableSpace S]
    {u v t : S → ℝ} (hu : Measurable u) (hv : Measurable v) (ht : Measurable t) :
    Measurable (fun x => orientedInterval (u x) (v x) (t x)) := by
  unfold orientedInterval
  exact (measurable_const.ite ((measurableSet_lt hv ht).inter (measurableSet_le ht hu)) measurable_const).sub
    (measurable_const.ite ((measurableSet_lt hu ht).inter (measurableSet_le ht hv)) measurable_const)

theorem measurable_sampledTimeWeight {d : ℝ} (hd : 0 < d) (σ : Measure ℝ) [SFinite σ] :
    Measurable (sampledTimeWeight d σ) := by
  have h₁ : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      mo d (p.1.2-p.2) * orientedInterval p.1.1.2 p.2 p.1.1.1) :=
    ((mo_cont d).measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).mul
      (measurable_orientedInterval_comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
        measurable_snd (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  have h₂ : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      mo d (p.2-p.1.2) * ∫ v, orientedInterval p.1.2 v p.1.1 ∂timeSample d p.2) := by
    simp_rw [integral_timeSample hd]
    exact ((mo_cont d).measurable.comp (measurable_snd.sub (measurable_snd.comp measurable_fst))).mul
      (h₁.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact (h₂.stronglyMeasurable.integral_prod_right' (ν := σ)).measurable

theorem aestronglyMeasurable_sampledTimeIntegrand {d : ℝ} (hd : 0 < d) (σ : Measure ℝ) (u t : ℝ) :
    AEStronglyMeasurable (fun w => mo d (w-u) * ∫ v, orientedInterval u v t ∂timeSample d w) σ := by
  simp_rw [integral_timeSample hd]
  have h₂ : Measurable (fun p : ℝ × ℝ => mo d (p.1-p.2)*orientedInterval u p.2 t) :=
    ((mo_cont d).measurable.comp (measurable_fst.sub measurable_snd)).mul
      (measurable_orientedInterval_comp measurable_const measurable_snd measurable_const)
  exact (((mo_cont d).measurable.comp (measurable_id.sub measurable_const)).mul
    (h₂.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable).aestronglyMeasurable

theorem sampledTimeWeight_support {d a b : ℝ} (hd : 0 < d) (σ : Measure ℝ)
    (hσ : ∀ᵐ w ∂σ, w ∈ Icc a b) :
    Function.support (sampledTimeWeight d σ) ⊆ Icc (a-d) (b+d) ×ˢ Icc (a-d) (b+d) := by
  intro z hz
  by_contra hn
  apply hz
  change connectionTimeKernel σ (timeSample d) (mo d) z.2 z.1 = 0
  rcases not_and_or.mp hn with h | h
  · exact connectionTimeKernel_zero_of_window σ (timeSample d) (mo d)
      (fun _ hx => mo_zero hd hx.le) hσ (ae_timeSample_mem_Icc hd) h
  · apply integral_eq_zero_of_ae
    filter_upwards [hσ] with w hw
    change mo d (w-z.2) * (∫ v, orientedInterval z.2 v z.1 ∂timeSample d w) = 0
    have hfar : d ≤ |w-z.2| := by
      rcases not_and_or.mp h with hh | hh
      · exact (by linarith [hw.1,lt_of_not_ge hh] : d ≤ w-z.2).trans (le_abs_self _)
      · exact (by linarith [hw.2,lt_of_not_ge hh] : d ≤ -(w-z.2)).trans (neg_le_abs _)
    rw [mo_zero hd hfar,zero_mul]

theorem sampledTimeWeight_integrable {d a b : ℝ} (hd : 0 < d) (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (hσ : ∀ᵐ w ∂σ, w ∈ Icc a b) :
    Integrable (sampledTimeWeight d σ) ∧ Integrable (fun z => (sampledTimeWeight d σ z)^2) := by
  let : Fact (0 < d) := ⟨hd⟩
  let S : Set (ℝ × ℝ) := Icc (a-d) (b+d) ×ˢ Icc (a-d) (b+d)
  let W := sampledTimeWeight d σ
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hs : Function.support W ⊆ S := sampledTimeWeight_support hd σ hσ
  have hm : Measurable W := measurable_sampledTimeWeight hd σ
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -d) (b := d)).exists_bound_of_continuousOn (mo_cont d).continuousOn
  let D := max 0 C
  have hD : 0 ≤ D := le_max_left _ _
  have hB (t : ℝ) : ‖mo d t‖ ≤ D := by
    by_cases h : |t| ≤ d
    · exact (hC t (abs_le.mp h)).trans (le_max_right _ _)
    · rw [mo_zero hd (le_of_lt (lt_of_not_ge h)),norm_zero]
      exact hD
  have hK (z : ℝ × ℝ) : ‖W z‖ ≤ D := by
    have hi : Integrable (fun w => mo d (w-z.2)) σ :=
      (integrable_const D).mono' ((mo_cont d).measurable.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun w => hB (w-z.2))
    rw [Real.norm_eq_abs]
    refine (abs_connectionTimeKernel_le σ (timeSample d) (mo d) (mo_nonneg hd) z.2 z.1 hi
      (aestronglyMeasurable_sampledTimeIntegrand hd σ z.2 z.1)).trans ?_
    have hnorm := norm_integral_le_of_norm_le_const (μ := σ) (f := fun w => mo d (w-z.2)) (C := D)
      (ae_of_all _ fun w => hB (w-z.2))
    rw [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] at hnorm
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hnorm)
  have hs₂ : Function.support (fun z => (W z)^2) ⊆ S := fun z hz => hs
    (fun h => hz (by simp [h]))
  have hOn (B : ℝ) : IntegrableOn (fun _ : ℝ × ℝ => B) S volume :=
    continuous_const.continuousOn.integrableOn_compact hS
  refine ⟨(integrableOn_iff_integrable_of_support_subset hs).mp
    ((hOn D).mono' hm.aestronglyMeasurable (ae_of_all _ hK)),
    (integrableOn_iff_integrable_of_support_subset hs₂).mp
      ((hOn (D^2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_)⟩
  exact ae_of_all _ fun z => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK z) _

theorem cosetLayer_curvature_timeSample {G : Type*} [Group G] (F : Bost.An.SmoothField G)
    (K : F.Lab → F.Lab → ℝ) {d a b : ℝ} (hd : 0 < d) (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (hσ : ∀ᵐ w ∂σ, w ∈ Icc a b) {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E)
    (v : ℤ → ℝ) {labels : ℤ → G} (hl : Bost.An.Tame labels) (s : ℝ) (i j : ℤ) :
    Bost.An.Conn.pd (fun w => cosetLayerCoefficient F K (sampledTimeWeight d σ) E w labels s j) i v -
      Bost.An.Conn.pd (fun w => cosetLayerCoefficient F K (sampledTimeWeight d σ) E w labels s i) j v =
      ∫ z, sampledTimeWeight d σ z * (layD F K E labels s i j v z - layD F K E labels s j i v z) := by
  refine cosetLayer_curvature F K (S := Icc (a-d) (b+d) ×ˢ Icc (a-d) (b+d)) (isCompact_Icc.prod isCompact_Icc)
    (sampledTimeWeight_integrable hd σ hσ).1 ?_ hE v hl s i j
  intro z hz
  by_contra h
  exact hz (sampledTimeWeight_support hd σ hσ h)

def sampledLayerConnection {G : Type*} [Group G] (F : Bost.An.SmoothField G)
    (K : F.Lab → F.Lab → ℝ) (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j)
    {d : ℝ} (hd : 0 < d) (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e) (hsize : ds.sum+d ≤ 1/4)
    (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E) {r : ℝ} (hE : Dist E r) (hr : r < 1/8) :
    Bost.An.Conn G := by
  let σ := timeCentreChain (-1/2) ds
  letI : IsProbabilityMeasure σ := timeCentreChain_probability (-1/2) ds hds
  have hσ := ae_timeCentreChain_mem_Icc (-1/2) ds hds
  refine cosetLayerConnection F K hKg (sampledTimeWeight d σ) (sampledTimeWeight_integrable hd σ hσ).1
    (measurable_sampledTimeWeight hd σ) ?_ E hs hE hr
  intro z hz
  by_contra h
  obtain ⟨ht,hu⟩ := sampledTimeWeight_support hd σ hσ h
  apply hz
  exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,⟨by linarith [hu.1],by linarith [hu.2]⟩⟩

end Bost.LocallyCompact
