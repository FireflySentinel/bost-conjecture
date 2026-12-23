module

public import Bost.LocallyCompact.CosetTimeSampling
public import Bost.LocallyCompact.CosetLayerVelocity

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Filter

namespace Bost.LocallyCompact

open Bost.An.Cn

def timeLayerDensity (d : ℝ) (W : ℝ × ℝ → ℝ) (p q : ℝ × ℝ) : ℝ :=
  mo d (q.1-p.2) * (mo d (q.1-q.2) * orientedInterval p.2 q.2 p.1) * W p

theorem integral_sampledTimeWeight_swap {d : ℝ} (hd : 0 < d) (σ : Measure ℝ) [SFinite σ]
    (W : ℝ × ℝ → ℝ)
    (hI : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => timeLayerDensity d W z.1 z.2)
      ((volume : Measure (ℝ × ℝ)).prod (σ.prod volume))) :
    (∫ p : ℝ × ℝ, sampledTimeWeight d σ p * W p) =
      ∫ w, ∫ v, ∫ p : ℝ × ℝ, timeLayerDensity d W p (w,v) ∂volume ∂volume ∂σ := by
  let F := fun z : (ℝ × ℝ) × (ℝ × ℝ) => timeLayerDensity d W z.1 z.2
  have he : (∫ p : ℝ × ℝ, sampledTimeWeight d σ p * W p) =
      ∫ p : ℝ × ℝ, ∫ q, F (p,q) ∂(σ.prod volume) := by
    refine integral_congr_ae ?_
    filter_upwards [hI.prod_right_ae] with p hp
    rw [integral_prod _ hp]
    simp only [timeLayerDensity,sampledTimeWeight,connectionTimeKernel,integral_timeSample hd]
    simp_rw [integral_mul_const,integral_const_mul]
  rw [he, integral_integral_swap hI]
  exact integral_prod _ hI.integral_prod_right

theorem integrable_timeLayerDensity {d a b : ℝ} (hd : 0 < d) (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (hσ : ∀ᵐ w ∂σ, w ∈ Icc a b) (W : ℝ × ℝ → ℝ) (hW : Continuous W) :
    Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => timeLayerDensity d W z.1 z.2)
      ((volume : Measure (ℝ × ℝ)).prod (σ.prod volume)) := by
  let T : Set ℝ := Icc (a-d) (b+d)
  let R : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (T ×ˢ T) ×ˢ (univ ×ˢ T)
  let μ := (volume : Measure (ℝ × ℝ)).prod (σ.prod (volume : Measure ℝ))
  have hR : MeasurableSet R := (measurableSet_Icc.prod measurableSet_Icc).prod
    (MeasurableSet.univ.prod measurableSet_Icc)
  have hr : μ R ≠ ⊤ := by
    change ((volume : Measure (ℝ × ℝ)).prod (σ.prod volume)) ((T ×ˢ T) ×ˢ (univ ×ˢ T)) ≠ ⊤
    rw [Measure.prod_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod,measure_univ,one_mul]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne) measure_Icc_lt_top.ne
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -d) (b := d)).exists_bound_of_continuousOn (mo_cont d).continuousOn
  obtain ⟨N,hN⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (T ×ˢ T)).exists_bound_of_continuousOn hW.continuousOn
  have hM' (t : ℝ) : ‖mo d t‖ ≤ max 0 M := by
    by_cases h : |t| ≤ d
    · exact (hM t (abs_le.mp h)).trans (le_max_right _ _)
    · rw [mo_zero hd (le_of_lt (lt_of_not_ge h)),norm_zero]
      exact le_max_left _ _
  let C := (max 0 M)^2 * max 0 N
  have hi : Integrable (R.indicator (fun _ => C)) μ :=
    (integrableOn_const hr).integrable_indicator hR
  have hm : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => timeLayerDensity d W z.1 z.2) := by
    unfold timeLayerDensity
    have h1 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.1) := measurable_fst.comp measurable_snd
    have h2 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.2) := measurable_snd.comp measurable_fst
    have h3 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.2) := measurable_snd.comp measurable_snd
    have h4 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.1) := measurable_fst.comp measurable_fst
    exact (((mo_cont d).measurable.comp (h1.sub h2)).mul
      (((mo_cont d).measurable.comp (h1.sub h3)).mul (measurable_orientedInterval_comp h2 h3 h4))).mul
        (hW.measurable.comp measurable_fst)
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [quasiMeasurePreserving_snd.ae (quasiMeasurePreserving_fst.ae hσ)] with z hz
  change ‖timeLayerDensity d W z.1 z.2‖ ≤ R.indicator (fun _ => C) z
  by_cases hmR : z ∈ R
  · rw [indicator_of_mem hmR, timeLayerDensity,norm_mul,norm_mul,norm_mul]
    have hmO : ‖orientedInterval z.1.2 z.2.2 z.1.1‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs] using abs_orientedInterval_le z.1.2 z.2.2 z.1.1
    calc
      _ ≤ (max 0 M * (max 0 M * 1)) * max 0 N :=
        mul_le_mul (mul_le_mul (hM' _) (mul_le_mul (hM' _) hmO (norm_nonneg _) (le_max_left _ _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity))
          ((hN z.1 hmR.1).trans (le_max_right _ _))
          (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [C]; ring
  · have hfar {u : ℝ} (hu : u ∉ T) : d ≤ |z.2.1-u| := by
      rcases not_and_or.mp hu with h | h
      · exact (by linarith [hz.1,lt_of_not_ge h] : d ≤ z.2.1-u).trans (le_abs_self _)
      · exact (by linarith [hz.2,lt_of_not_ge h] : d ≤ -(z.2.1-u)).trans (neg_le_abs _)
    have hzero : timeLayerDensity d W z.1 z.2 = 0 := by
      by_cases hu : z.1.2 ∈ T
      · by_cases hv : z.2.2 ∈ T
        · have ht : z.1.1 ∉ T := fun ht => hmR ⟨⟨ht,hu⟩,mem_univ _,hv⟩
          rw [timeLayerDensity,orientedInterval_eq_zero_of_notMem hu hv ht,mul_zero,mul_zero,zero_mul]
        · rw [timeLayerDensity,mo_zero hd (hfar hv),zero_mul,mul_zero,zero_mul]
      · rw [timeLayerDensity,mo_zero hd (hfar hu),zero_mul,zero_mul]
    rw [indicator_of_notMem hmR,hzero,norm_zero]

theorem integral_timeLayerDensity_of_primitive (d w v : ℝ) (W H : ℝ × ℝ → ℝ) (hW : Continuous W)
    (hH : ∀ t u, HasDerivAt (fun s => H (s,u)) (W (t,u)) t)
    (hI : Integrable (fun p : ℝ × ℝ => timeLayerDensity d W p (w,v))) :
    (∫ p : ℝ × ℝ, timeLayerDensity d W p (w,v)) =
      ∫ u, mo d (w-u)*mo d (w-v)*(H (u,u)-H (v,u)) := by
  rw [Measure.volume_eq_prod] at hI ⊢
  rw [integral_prod_symm _ hI]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hu : Continuous (fun t : ℝ => W (t,u)) := hW.comp (continuous_id.prodMk continuous_const)
  have hFTC : (∫ t in v..u, W (t,u)) = H (u,u)-H (v,u) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hH t u) (hu.intervalIntegrable _ _)
  simp only [timeLayerDensity]
  have he (t : ℝ) : mo d (w-u) * (mo d (w-v)*orientedInterval u v t) * W (t,u) =
      (mo d (w-u)*mo d (w-v))*(orientedInterval u v t * W (t,u)) := by ring
  simp_rw [he, integral_const_mul, integral_orientedInterval_mul (fun t => W (t,u)) u v
    (hu.intervalIntegrable _ _),hFTC]

theorem integral_sampledTimeWeight_of_primitive {d a b : ℝ} (hd : 0 < d) (σ : Measure ℝ)
    [IsProbabilityMeasure σ] (hσ : ∀ᵐ w ∂σ, w ∈ Icc a b)
    (W H : ℝ × ℝ → ℝ) (hW : Continuous W)
    (hH : ∀ t u, HasDerivAt (fun s => H (s,u)) (W (t,u)) t) :
    (∫ p : ℝ × ℝ, sampledTimeWeight d σ p * W p) =
      ∫ w, ∫ v, ∫ u, (H (u,u)-H (v,u)) ∂timeSample d w ∂timeSample d w ∂σ := by
  have hI := integrable_timeLayerDensity hd σ hσ W hW
  rw [integral_sampledTimeWeight_swap hd σ W hI]
  refine integral_congr_ae ?_
  have hx := ae_ae_of_ae_prod hI.prod_left_ae
  filter_upwards [hx] with w hw
  rw [integral_timeSample hd]
  refine integral_congr_ae ?_
  filter_upwards [hw] with v hv
  rw [integral_timeLayerDensity_of_primitive d w v W H hW hH hv,integral_timeSample hd, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun u => by dsimp only; ring)

open Bost.An
open scoped ContDiff

theorem sampledLayerConnection_theta {G : Type*} [Group G] (F : SmoothField G)
    (K : F.Lab → F.Lab → ℝ) (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j)
    {d : ℝ} (hd : 0 < d) (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e) (hsize : ds.sum+d ≤ 1/4)
    (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E) {r : ℝ} (hE : Dist E r) (hr : r < 1/8)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (s : ℝ) :
    let Y := fun t => F.Y (avg E v b (s+t))
    (sampledLayerConnection F K hKg hd ds hds hsize E hs hE hr).theta v b s =
      -(∫ w, ∫ v, ∫ u, (pair K (Y u) (Y u)-pair K (Y v) (Y u))
        ∂timeSample d w ∂timeSample d w ∂timeCentreChain (-1/2) ds) := by
  let σ := timeCentreChain (-1/2) ds
  let : IsProbabilityMeasure σ := timeCentreChain_probability (-1/2) ds hds
  let Y := fun t => F.Y (avg E v b (s+t))
  let W := fun p : ℝ × ℝ => pair K (tY F E v b (s+p.1)) (Y p.2)
  let H := fun p : ℝ × ℝ => pair K (Y p.1) (Y p.2)
  have hσ := ae_timeCentreChain_mem_Icc (-1/2) ds hds
  have hbox : ∀ z ∉ box, sampledTimeWeight d σ z = 0 := by
    intro z hz
    by_contra h
    obtain ⟨ht,hu⟩ := sampledTimeWeight_support hd σ hσ h
    apply hz
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
  have hθ := cosetLayerConnection_theta F K hKg (sampledTimeWeight d σ)
    (sampledTimeWeight_integrable hd σ hσ).1 (measurable_sampledTimeWeight hd σ) hbox E hs hE hr v hb s
  have hW : Continuous W := (Var.bil_smooth F K hb hs [none] [] (w := fun _ => v) (s := fun _ => s)
    (fun _ => contDiff_const) contDiff_const contDiff_id).continuous
  have hH (t u : ℝ) : HasDerivAt (fun t => H (t,u)) (W (t,u)) t := by
    obtain ⟨T,hT⟩ := Y_labels F hb
    have h₁ (p : ℝ × ℝ) : H p = ∑ i ∈ T, ∑ j ∈ T, K i j * Y p.1 i * Y p.2 j :=
      pair_fin K _ _ T (fun o ho => (hT o ho _ _ _ 0).1) (fun o ho => (hT o ho _ _ _ 0).1)
    have h₂ : W (t,u) = ∑ i ∈ T, ∑ j ∈ T, K i j * tY F E v b (s+t) i * Y u j :=
      pair_fin K _ _ T (fun o ho => (hT o ho _ _ _ 0).2.1) (fun o ho => (hT o ho _ _ _ 0).1)
    have hY (i : F.Lab) : HasDerivAt (fun z => Y z i) (tY F E v b (s+t) i) t := by
      have h := (Y_smooth F hb hs (w := fun _ : ℝ => v) (fun _ => contDiff_const) contDiff_id i).differentiable
        (by simp) (s+t)
      simpa only [Y,Function.comp_def,mul_one,tY,id_eq] using
        h.hasDerivAt.comp t ((hasDerivAt_id t).const_add s)
    simp_rw [h₁,h₂]
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((hY i).const_mul (K i j)).mul_const (Y u j)
  change (sampledLayerConnection F K hKg hd ds hds hsize E hs hE hr).theta v b s = _
  rw [show (sampledLayerConnection F K hKg hd ds hds hsize E hs hE hr).theta v b s =
    -(∫ z, sampledTimeWeight d σ z*W z) from hθ, integral_sampledTimeWeight_of_primitive hd σ hσ W H hW hH]

end Bost.LocallyCompact
