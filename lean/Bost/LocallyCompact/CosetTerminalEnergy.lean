module

public import Bost.LocallyCompact.CosetLayerGain
public import Bost.LocallyCompact.CosetMollifierFisher
public import Bost.LocallyCompact.CosetTransportEnergy

@[expose] public section

noncomputable section
open Set MeasureTheory Function
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G : Type*} [Group G]

def terminalPair {I : Type*} (i j : I) : ℝ := if i = j then 1 else 0

theorem terminalPair_smul {I : Type*} [MulAction G I] (g : G) (i j : I) :
    terminalPair (g • i) (g • j) = terminalPair i j := by
  simp only [terminalPair, (MulAction.injective g).eq_iff]

private theorem terminalPair_eq_sum {I : Type*} (T : Finset I) (Y Z : I → ℝ)
    (hY : ∀ i ∉ T, Y i = 0) (hZ : ∀ i ∉ T, Z i = 0) :
    pair terminalPair Y Z = ∑ i : T, Y i.1*Z i.1 := by
  rw [pair_fin _ _ _ T hY hZ, Finset.sum_coe_sort (f := fun i => Y i*Z i)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by simp [terminalPair,Ne.symm hj])]
  simp [terminalPair]

theorem translated_timeSample_integral {d : ℝ} (hd : 0 < d) (Y : ℝ → ℝ) (w s : ℝ) :
    (∫ t, Y (s+t) ∂timeSample d w) = ∫ t, Y t ∂timeSample d (s+w) := by
  simp_rw [integral_timeSample hd]
  have h := integral_add_left_eq_self (μ := volume) (f := fun t => mo d (s+w-t)*Y t) s
  simpa only [show ∀ t : ℝ, s+w-(s+t) = w-t by intro; ring] using h

theorem terminalLayer_theta_velocity (F : SmoothField G) {d a : ℝ}
    (hd : 0 < d) (hd₀ : d ≤ 1/4) (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E) (hE : Dist E a) (ha : a < 1/8)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (T : Finset F.Lab)
    (hT : ∀ t i, i ∉ T → F.Y (avg E v b t) i = 0) {B : ℝ}
    (hB : 0 ≤ B) (hY : ∀ t i, |F.Y (avg E v b t) i| ≤ B) (s : ℝ) :
    let C := sampledLayerConnection F terminalPair terminalPair_smul hd [] (by simp) (by simpa using hd₀) E hs hE ha
    let π := fun s (i : T) => ∫ t, F.Y (avg E v b t) i.1 ∂timeSample d (s-1/2)
    let J := ∫ t, (deriv (mo d) t)^2/(mo d t)
    (∑ i, (deriv (fun s => π s i) s)^2) ≤ J*(-C.theta v b s) := by
  dsimp only
  let C := sampledLayerConnection F terminalPair terminalPair_smul hd [] (by simp) (by simpa using hd₀) E hs hE ha
  let Y := fun t (i : T) => F.Y (avg E v b t) i.1
  let M := fun x (i : T) => ∫ t, Y t i ∂timeSample d x
  let J := ∫ t, (deriv (mo d) t)^2/(mo d t)
  let x := s-1/2
  have hc (i : T) : Continuous (fun t => Y t i) :=
    (Y_smooth F hb hs (w := fun _ : ℝ => v) (fun _ => contDiff_const) contDiff_id i.1).continuous
  have hπ (i : T) : deriv (fun t => M (t-1/2) i) s = deriv (fun t => M t i) x := by
    have hl : ContDiff ℝ ∞ (fun t => M t i) := by
      simp_rw [M,moll_integral hd]
      exact cv_smooth hd (hc i).locallyIntegrable
    have h := (((hl.differentiable (by simp)) x).hasDerivAt.comp s ((hasDerivAt_id' s).sub_const (1/2))).deriv
    simpa only [mul_one,Function.comp_def] using h
  have hF := terminalTimeSample_velocity_bound hd Y (fun i => (hc i).measurable) hB (fun t i => hY t i.1) x
  dsimp only at hF
  have hθ := sampledLayerConnection_theta F terminalPair terminalPair_smul hd [] (by simp)
    (by simpa using hd₀) E hs hE ha v hb s
  let ν := timeSample d (-1/2)
  let : Fact (0 < d) := ⟨hd⟩
  let Z := fun t (i : T) => Y (s+t) i
  have hZi (i : T) : Integrable (fun t => Z t i) ν :=
    (integrable_const B).mono' ((hc i).comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hY (s+t) i.1)
  have hZm (t : ℝ) (i : T) : ‖Z t i‖ ≤ B := by simpa only [Real.norm_eq_abs] using hY (s+t) i.1
  have hpair (t u : ℝ) : pair terminalPair (F.Y (avg E v b (s+t))) (F.Y (avg E v b (s+u))) =
      ∑ i : T, Z t i*Z u i := terminalPair_eq_sum T _ _ (hT (s+t)) (hT (s+u))
  have hδ (t u : ℝ) : (∑ i : T, ∑ j : T, terminalPair i j*Z t i*Z u j) = ∑ i : T, Z t i*Z u i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by simp [terminalPair,Ne.symm hj])]
    simp [terminalPair]
  have hgap := integral_layerPair_gap ν terminalPair Z hZi hZm
  simp_rw [hδ] at hgap
  have hdiag : (∑ i : T, ∑ j : T, terminalPair i j*(∫ v, Z v i ∂ν)*(∫ u, Z u j ∂ν)) =
      ∑ i : T, (∫ v, Z v i ∂ν)^2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by simp [terminalPair,Ne.symm hj])]
    simp [terminalPair,pow_two]
  rw [hdiag,integral_finsetSum _ (fun i _ => (hZi i).bdd_mul (c := B) (hZi i).aestronglyMeasurable
    (ae_of_all _ fun t => hZm t i))] at hgap
  have hmean (i : T) : (∫ t, Z t i ∂ν) = M x i := by
    simpa only [Z,ν,M,x,sub_eq_add_neg,neg_div] using translated_timeSample_integral hd (fun t => Y t i) (-1/2) s
  have hmean₂ (i : T) : (∫ t, Z t i*Z t i ∂ν) = ∫ t, (Y t i)^2 ∂timeSample d x := by
    simpa only [Z,ν,x,sub_eq_add_neg,neg_div,pow_two] using translated_timeSample_integral hd (fun t => Y t i*Y t i) (-1/2) s
  simp_rw [hmean₂,hmean] at hgap
  simp only [timeCentreChain,integral_dirac] at hθ
  simp_rw [hpair] at hθ
  have hθ' : -C.theta v b s = (∫ v, ∫ u, ((∑ i : T, Z u i*Z u i)-(∑ i : T, Z v i*Z u i)) ∂ν ∂ν) := by
    rw [hθ,neg_neg]
  change (∑ i, (deriv (fun t => M (t-1/2) i) s)^2) ≤ J*(-C.theta v b s)
  simp_rw [hπ,hθ',hgap]
  exact hF

theorem terminalLayer_theta_displacement (F : SmoothField G) {d a : ℝ}
    (hd : 0 < d) (hd₀ : d ≤ 1/4) (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E) (hE : Dist E a) (ha : a < 1/8)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (T : Finset F.Lab)
    (hT : ∀ t i, i ∉ T → F.Y (avg E v b t) i = 0) {B : ℝ}
    (hB : 0 ≤ B) (hY : ∀ t i, |F.Y (avg E v b t) i| ≤ B)
    {s₀ s₁ : ℝ} (ht : s₀ ≤ s₁) :
    let C := sampledLayerConnection F terminalPair terminalPair_smul hd [] (by simp) (by simpa using hd₀) E hs hE ha
    let π := fun s (i : T) => ∫ t, F.Y (avg E v b t) i.1 ∂timeSample d (s-1/2)
    let J := ∫ t, (deriv (mo d) t)^2/(mo d t)
    (∑ i, (π s₁ i-π s₀ i)^2) ≤ J*(s₁-s₀)*(∫ s in s₀..s₁, -C.theta v b s) := by
  dsimp only
  let C := sampledLayerConnection F terminalPair terminalPair_smul hd [] (by simp) (by simpa using hd₀) E hs hE ha
  let π := fun s (i : T) => ∫ t, F.Y (avg E v b t) i.1 ∂timeSample d (s-1/2)
  let J := ∫ t, (deriv (mo d) t)^2/(mo d t)
  have hπ (i : T) : ContDiff ℝ ∞ (fun s => π s i) := by
    have hY' := Y_smooth F hb hs (w := fun _ : ℝ => v) (fun _ => contDiff_const) contDiff_id i.1
    simp_rw [π,moll_integral hd]
    exact (cv_smooth hd hY'.continuous.locallyIntegrable).comp (contDiff_id.sub contDiff_const)
  have hθ : Continuous (fun s => -C.theta v b s) := by
    have h := (C.theta_joint hb v 0).continuous.comp
      (continuous_const.prodMk continuous_id : Continuous fun s : ℝ => (v 0,s))
    change Continuous (-(fun s => C.theta v b s))
    simpa only [Function.comp_def, Function.update_eq_self] using h.neg
  have hJ : 0 ≤ J := integral_nonneg fun t => div_nonneg (sq_nonneg _) (mo_nonneg hd t)
  let D := fun s i => deriv (fun t => π t i) s
  have hDc (i : T) : Continuous fun s => D s i := (hπ i).continuous_deriv (by simp)
  exact terminal_displacement_sq_le π D (fun s => -C.theta v b s) ht hJ
    (fun s _ i => ((hπ i).differentiable (by simp) s).hasDerivAt)
    (fun i => (memLp_two_iff_integrable_sq (hDc i).aestronglyMeasurable).mpr
      (((hDc i).pow 2).continuousOn.integrableOn_compact isCompact_Icc))
    (hθ.continuousOn.integrableOn_compact isCompact_Icc)
    (fun s _ => terminalLayer_theta_velocity F hd hd₀ E hs hE ha v hb T hT hB hY s)

end Bost.LocallyCompact
