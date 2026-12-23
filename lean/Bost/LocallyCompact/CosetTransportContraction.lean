module

public import Bost.LocallyCompact.CosetFieldVelocity
public import Bost.LocallyCompact.CosetLayerContraction
public import Bost.LocallyCompact.CosetDyadicCurvature

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G : Type*} [Group G]

theorem cdfSampledLayerConnection_beta_le (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i k, K (g • i) (g • k) = K i k) (hK : ∀ i k, |K i k| ≤ 1)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) (h₂ : ∀ j, 2*δ j ≤ δ (j+1)) (j : ℕ)
    {d : ℝ} (hd : 0 < d) (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e) (hsize : ds.sum+d ≤ 1/4)
    (hr : 2*δ j < 1/8) (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (hv : Monotone v) (s : ℝ) (i : ℤ)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hkernel : ∀ z, |sampledTimeWeight d (timeCentreChain (-1/2) ds) z| ≤ C)
    (hbound : ∀ P, IsProb P → ∀ g h (S : Finset F.Lab),
      (∑ o ∈ S, |Dd (jump g h) (fun P => F.Y P o) P|) ≤ M) :
    |(sampledLayerConnection F K hKg hd ds hds hsize
      (cdf δ j) (cdf_smooth hδ j) (cdf_dist hδ h₂ j) hr).beta v b s i| ≤
      64*C*(Cmu 1)^2*(d/(δ j))*M^2 := by
  let V := 2*Cmu 1*(δ j)⁻¹*M
  have hv' (S : Finset F.Lab) (t : ℝ) : (∑ o ∈ S, |tY F (cdf δ j) v b (s+t) o|) ≤ V := by
    cases j with
    | zero =>
      rw [cdf_zero]
      exact smoothField_time_abs_le F heav_dist (hδ 0) hbound v hb hv (s+t) S
    | succ k =>
      rw [cdf_succ]
      exact smoothField_time_abs_le F (cdf_dist' hδ k) (hδ (k+1)) hbound v hb hv (s+t) S
  have hV : 0 ≤ V := by
    dsimp only [V]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Cmu_nonneg 1)) (inv_nonneg.mpr (hδ j).le)) hM
  have hB : 0 ≤ (δ j)⁻¹*Cmu 1 := mul_nonneg (inv_nonneg.mpr (hδ j).le) (Cmu_nonneg 1)
  have hcut (S : Finset F.Lab) : Integrable (fun t => ∑ o ∈ S, |dY F (cdf δ j) v b i (s+t) o|) ∧
      (∫ t, ∑ o ∈ S, |dY F (cdf δ j) v b i (s+t) o|) ≤ 4*Cmu 1*M := by
    have hh := smoothField_cut_abs_integrable F (cdf_dist hδ h₂ j)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hδ j).le) (cdf_smooth hδ j) hB hM
      (fun t => by simpa only [iteratedDeriv_one,pow_one] using cdf_iter_bound hδ j 1 t)
      hbound v hb hv s i S
    refine ⟨hh.1,hh.2.trans_eq ?_⟩
    field_simp [(hδ j).ne']
    ring
  refine (sampledLayerConnection_beta_le F K hKg hK hd ds hds hsize
    (cdf δ j) (cdf_smooth hδ j) (cdf_dist hδ h₂ j) hr v hb s i hC hV hkernel hcut hv').trans_eq ?_
  unfold V
  rw [div_eq_mul_inv]
  ring

section CosetFields

variable {X : Type*} [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

theorem sampledTimeWeight_le_of_mollifier_bound {d C : ℝ} (hd : 0 < d) (_ : 0 ≤ C)
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (hmo : ∀ t, mo d t ≤ C) (z : ℝ × ℝ) :
    |sampledTimeWeight d σ z| ≤ C := by
  let : Fact (0 < d) := ⟨hd⟩
  have hB (t : ℝ) : ‖mo d t‖ ≤ C := by rw [Real.norm_eq_abs,abs_of_nonneg (mo_nonneg hd t)]; exact hmo t
  have hi : Integrable (fun w => mo d (w-z.2)) σ :=
    (integrable_const C).mono' ((mo_cont d).measurable.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun w => hB (w-z.2))
  refine (abs_connectionTimeKernel_le σ (timeSample d) (mo d) (mo_nonneg hd) z.2 z.1 hi
    (aestronglyMeasurable_sampledTimeIntegrand hd σ z.2 z.1)).trans ?_
  have hnorm := norm_integral_le_of_norm_le_const (μ := σ) (f := fun w => mo d (w-z.2)) (C := C)
    (ae_of_all _ fun w => hB (w-z.2))
  rw [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] at hnorm
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hnorm)

theorem dyadicIntermediate_beta_le {r L n : ℝ} (hr : 0 < r) (hL : 0 < L) (hn : 0 < n)
    (Λ : ℕ → ℝ) (hΛ : ∀ j, 0 < Λ j)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    {B : ℝ} (hB : 0 ≤ B) (hcutU : ∀ t, |deriv (scoreCutoff 0.70 0.75) t| ≤ B)
    (hcutD : ∀ t, |deriv (scoreCutoff 0.55 0.60) t| ≤ B)
    {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) (hmo : ∀ t, mo ρ t ≤ C) {l : ℕ}
    (hρ' : ρ < 1/32) (hl : dyadicTimeScale L n l ≤ 1/32)
    (j : Fin l) (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (hv : Monotone v) (s : ℝ) (i : ℤ) :
    let δ := dyadicTimeScale L n
    let Cj := cosetIntermediateConnection (G := G) hr Λ hΛ h₂ h₄ h₆ o δ (dyadicTimeScale_pos hL hn)
      hρ (dyadicTimeScale_total hL hn l hl hρ') j
    let A := 16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ j))+(17/4)*(Λ j)^2
    |Cj.beta v b s i| ≤ 256*C*(Cmu 1)^2*A := by
  dsimp only
  let δ := dyadicTimeScale L n
  have hδ := dyadicTimeScale_pos hL hn
  let ds := futureScales δ ρ l (j+1)
  have hds := futureScales_pos δ ρ l (j+1) hδ hρ
  let σ := timeCentreChain (-1/2) ds
  let : IsProbabilityMeasure σ := timeCentreChain_probability _ _ hds
  have hmeasure : σ ≤ ENNReal.ofReal C • (volume : Measure ℝ) :=
    timeCentreChain_bound (-1/2) _ (fun e he => hds _ (List.mem_append_left _ he)) ρ C hmo
  have ht : 2*δ j < 1/8 := by linarith [(dyadicTimeScale_mono hL hn j.isLt.le).trans hl]
  let A := 16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ j))+(17/4)*(Λ j)^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hbnd := cdfSampledLayerConnection_beta_le
    ((CosetSpatialField.intermediateField (G := G) hr (hΛ j) h₂ h₄ h₆).pullback o)
    (cosetSpatialPair r) (cosetSpatialPair_smul r) (cosetSpatialPair_abs_le r) δ hδ
    (fun j => (dyadicTimeScale_succ L n j).ge) j (hδ (j+1)) ds hds
    (futureScales_window j.isLt hδ (dyadicTimeScale_total hL hn l hl hρ')) ht v hb hv s i hC
    (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg 2))
    (abs_sampledTimeWeight_le (hδ (j+1)) hC σ hmeasure)
    (intermediateField_abs_direction_le hr (hΛ j) h₂ h₄ h₆ o hN hB hcutU hcutD)
  refine hbnd.trans_eq ?_
  have he : δ (j+1)/δ j = 2 := by
    change dyadicTimeScale L n (j+1)/dyadicTimeScale L n j = 2
    rw [dyadicTimeScale_succ,mul_div_cancel_right₀ _ (hδ j).ne']
  rw [he,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem dyadicTerminal_beta_le {r L n : ℝ} (hr : 0 < r) (hL : 0 < L) (hn : 0 < n)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite) (o : X)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    {B C D : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hcut : ∀ t, |deriv (scoreCutoff 0.58 0.69) t| ≤ B)
    (htr : ∀ t, |deriv Real.smoothTransition t| ≤ C) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/32)
    (hmo : ∀ t, mo ρ t ≤ D) {l : ℕ} (hl₀ : (1/64:ℝ) ≤ dyadicTimeScale L n l)
    (hl₁ : dyadicTimeScale L n l ≤ 1/32)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (hv : Monotone v) (s : ℝ) (i : ℤ) :
    let δ := dyadicTimeScale L n
    let Cf := cosetTerminalConnection (G := G) hr h₂ o δ (dyadicTimeScale_pos hL hn)
      hρ (dyadicTimeScale_total hL hn l hl₁ hρ')
    let A := (16+16*(1+2*C)^2)*(N:ℝ)*B^2
    |Cf.beta v b s i| ≤ 128*D*(Cmu 1)^2*A := by
  dsimp only
  let δ := dyadicTimeScale L n
  have hδ := dyadicTimeScale_pos hL hn
  let A := (16+16*(1+2*C)^2)*(N:ℝ)*B^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let σ := timeCentreChain (-1/2) []
  let : IsProbabilityMeasure σ := timeCentreChain_probability (-1/2) [] (by simp)
  have hab (i j : X) : |terminalPair i j| ≤ 1 := by unfold terminalPair; split <;> norm_num
  have h := cdfSampledLayerConnection_beta_le
    ((CosetSpatialField.terminalField (G := G) hr h₂).pullback o) terminalPair terminalPair_smul hab
    δ hδ (fun j => (dyadicTimeScale_succ L n j).ge) l hρ [] (by simp)
    (by simpa using (show ρ ≤ 1/4 by linarith)) (show 2*δ l < 1/8 by linarith) v hb hv s i hD
    (Real.sqrt_nonneg A) (sampledTimeWeight_le_of_mollifier_bound hρ hD σ hmo)
    (terminalField_abs_direction_le hr h₂ h₄ o hN hB hC hcut htr)
  rw [Real.sq_sqrt hA] at h
  refine h.trans ?_
  have hratio : ρ/δ l ≤ 2 := (div_le_iff₀ (hδ l)).mpr (by linarith)
  calc
    _ ≤ 64*D*(Cmu 1)^2*2*A := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hratio (by positivity)) hA
    _ = _ := by ring

end CosetFields

end Bost.LocallyCompact
