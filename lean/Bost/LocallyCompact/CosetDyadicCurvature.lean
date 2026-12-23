module

public import Bost.LocallyCompact.CosetIntermediateCurvature
public import Bost.LocallyCompact.CosetTerminalCurvature
public import Bost.LocallyCompact.CosetCurvatureSum
public import Bost.LocallyCompact.CosetDyadicEnergy

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

universe uLab
variable {G : Type*} {X : Type uLab} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

private theorem cdf_deriv_le {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (j : ℕ) (u : ℝ) :
    |deriv (cdf δ j) u| ≤ (δ j)⁻¹*Cmu 1 := by
  simpa only [iteratedDeriv_one,pow_one] using cdf_iter_bound hδ j 1 u

theorem futureScales_kernel_sq_le {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) {ρ C : ℝ}
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hmo : ∀ x, mo ρ x ≤ C) {l j : ℕ} (hj : j < l)
    (htotal : ρ+(∑ i ∈ Finset.range (l+1), δ i) < 1/8) :
    let σ := timeCentreChain (-1/2) (futureScales δ ρ l (j+1))
    (∫ z, (sampledTimeWeight (δ (j+1)) σ z)^2) ≤ 2*C^2*δ (j+1) := by
  dsimp only
  let ds := futureScales δ ρ l (j+1)
  let σ := timeCentreChain (-1/2) ds
  have hds := futureScales_pos δ ρ l (j+1) hδ hρ
  let : IsProbabilityMeasure σ := timeCentreChain_probability _ _ hds
  have hsumbound : ds.sum + δ (j+1) ≤ 1/4 := futureScales_window hj hδ htotal
  have hds_n : 0 ≤ ds.sum := List.sum_nonneg fun e he => (hds e he).le
  have hmeasure : σ ≤ ENNReal.ofReal C • (volume : Measure ℝ) := by
    exact timeCentreChain_bound (-1/2) _ (fun e he => hds _ (List.mem_append_left _ he)) ρ C hmo
  have h := sampledTimeWeight_sq_le (hδ (j+1))
    (show -1/2-ds.sum ≤ -1/2+ds.sum by linarith) hC σ
    (ae_timeCentreChain_mem_Icc _ _ hds) hmeasure
  refine h.trans ?_
  have hb : (-1/2+ds.sum)-(-1/2-ds.sum)+2*δ (j+1) ≤ 1/2 := by linarith
  convert mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg C) (mul_nonneg (by norm_num : 0 ≤ (4:ℝ)) (hδ (j+1)).le)) using 1 ; ring

theorem dyadicIntermediate_curvature_rep {r L n : ℝ} (hr : 0 < r) (hL : 0 < L) (hn : 0 < n)
    (Λ : ℕ → ℝ) (hΛ : ∀ j, 0 < Λ j)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    {B : ℝ} (hB : 0 ≤ B) (hcutU : ∀ t, |deriv (scoreCutoff 0.70 0.75) t| ≤ B)
    (hcutD : ∀ t, |deriv (scoreCutoff 0.55 0.60) t| ≤ B)
    {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) (hmo : ∀ t, mo ρ t ≤ C) {l : ℕ}
    (hρ' : ρ < 1/32) (hl : dyadicTimeScale L n l ≤ 1/32)
    (j : Fin l) (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (hv : Monotone v) :
    let δ := dyadicTimeScale L n
    let Cj := cosetIntermediateConnection (G := G) hr Λ hΛ h₂ h₄ h₆ o δ (dyadicTimeScale_pos hL hn)
      hρ (dyadicTimeScale_total hL hn l hl hρ') j
    let A := 16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ j))+(17/4)*(Λ j)^2
    Nonempty (Rep.{uLab} univ (fun i => (4*(Cmu 1)^2*A)/(δ j)*(dist (b i • o) (b (i+1) • o)/r)^2)
      (8*C^2*δ (j+1)) (fun s => Cj.M v b s)) := by
  dsimp only
  let δ := dyadicTimeScale L n
  have hδ := dyadicTimeScale_pos hL hn
  have htot := dyadicTimeScale_total hL hn l hl hρ'
  let ds := futureScales δ ρ l (j+1)
  have h₀ : 2*δ j < 1/8 := by
    linarith [(dyadicTimeScale_mono hL hn j.isLt.le).trans hl]
  have hE := cdf_dist hδ (fun k => (dyadicTimeScale_succ L n k).ge) j
  have h := intermediate_curvature_rep hr (hΛ j) h₂ h₄ h₆ o hN hB hcutU hcutD
    (hδ (j+1)) ds (futureScales_pos δ ρ l (j+1) hδ hρ) (futureScales_window j.isLt hδ htot)
    (cdf δ j) (cdf_smooth hδ j) hE (mul_nonneg (by norm_num) (hδ j).le) h₀ (cdf_deriv_le hδ j) v hb hv
  obtain ⟨P⟩ := h
  refine ⟨P.weaken (fun i => le_of_eq ?_) ?_⟩
  · have hDj := (hδ j).ne'
    field_simp ; ring
  · have hk := futureScales_kernel_sq_le hδ hρ hC hmo j.isLt htot
    exact (mul_le_mul_of_nonneg_left hk (by norm_num : 0 ≤ (4:ℝ))).trans_eq (by ring)

theorem dyadicTerminal_curvature_rep {r L n : ℝ} (hr : 0 < r) (hL : 0 < L) (hn : 0 < n)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite) (o : X)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcut : ∀ t, |deriv (scoreCutoff 0.58 0.69) t| ≤ B)
    (htr : ∀ t, |deriv Real.smoothTransition t| ≤ C) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/32)
    {l : ℕ} (hl₀ : (1/64:ℝ) ≤ dyadicTimeScale L n l) (hl₁ : dyadicTimeScale L n l ≤ 1/32)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (hv : Monotone v) :
    let δ := dyadicTimeScale L n
    let Cf := cosetTerminalConnection (G := G) hr h₂ o δ (dyadicTimeScale_pos hL hn)
      hρ (dyadicTimeScale_total hL hn l hl₁ hρ')
    let A := (16+16*(1+2*C)^2)*(N:ℝ)*B^2
    Nonempty (Rep.{uLab} univ (fun i => 512*(Cmu 1)^2*A*(dist (b i • o) (b (i+1) • o)/r)^2)
      (∫ p, (sampledTimeWeight ρ (timeCentreChain (-1/2) []) p)^2) (fun s => Cf.M v b s)) := by
  dsimp only
  let δ := dyadicTimeScale L n
  let A := (16+16*(1+2*C)^2)*(N:ℝ)*B^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hδ := dyadicTimeScale_pos hL hn
  have hE := cdf_dist hδ (fun k => (dyadicTimeScale_succ L n k).ge) l
  have h := terminal_curvature_rep hr h₂ h₄ o hN hB hC hcut htr hρ
    (by linarith : ρ ≤ 1/4) (cdf δ l) (cdf_smooth hδ l) hE (mul_nonneg (by norm_num) (hδ l).le)
    (by linarith : 2*δ l < 1/8) (cdf_deriv_le hδ l) v hb hv
  obtain ⟨P⟩ := h
  refine ⟨P.weaken (fun i => ?_) le_rfl⟩
  let u := (dist (b i • o) (b (i+1) • o)/r)^2
  have hμ : 0 ≤ Cmu 1 := Cmu_nonneg 1
  have hδinv : (δ l)⁻¹ ≤ 64 :=
    ((inv_le_inv₀ (hδ l) (by norm_num : 0 < (1/64:ℝ))).mpr hl₀).trans_eq (by norm_num)
  have hinv₂ : ((δ l)⁻¹)^2 ≤ 4096 :=
    (pow_le_pow_left₀ (inv_nonneg.mpr (hδ l).le) hδinv 2).trans_eq (by norm_num)
  change 2*(2*δ l)*(((δ l)⁻¹*Cmu 1)^2*A*u) ≤ 512*(Cmu 1)^2*A*u
  rw [mul_pow]
  calc
    _ = ((2*(2*δ l))*((δ l)⁻¹)^2)*((Cmu 1)^2*A*u) := by ring
    _ ≤ ((1/8)*4096)*((Cmu 1)^2*A*u) := mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith : 2*(2*δ l) ≤ 1/8) hinv₂ (sq_nonneg _) (by norm_num))
      (by dsimp only [u]; positivity)
    _ = _ := by ring

theorem dyadicTransport_curvature_wedge {r L n : ℝ} (hr : 0 < r) (hL : 0 < L) (hn : 0 < n)
    (Λ : ℕ → ℝ) (hΛ : ∀ j, 0 < Λ j)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcutU : ∀ t, |deriv (scoreCutoff 0.70 0.75) t| ≤ B)
    (hcutD : ∀ t, |deriv (scoreCutoff 0.55 0.60) t| ≤ B)
    (hcutF : ∀ t, |deriv (scoreCutoff 0.58 0.69) t| ≤ B)
    (htr : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    {ρ H : ℝ} (hρ : 0 < ρ) (hH : 0 ≤ H) (hmo : ∀ t, mo ρ t ≤ H) {l : ℕ}
    (hρ' : ρ < 1/32) (hl₀ : (1/64:ℝ) ≤ dyadicTimeScale L n l) (hl₁ : dyadicTimeScale L n l ≤ 1/32)
    {A : ℝ} (hA : 0 ≤ A)
    (hfit : ∀ j : Fin l, 16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ j))+(17/4)*(Λ j)^2 ≤ A*r^2*(1+j:ℝ)^4)
    {τ nF : ℝ} (hτ : τ ∈ Icc 0 1) (hnF : 0 < nF) (v : ℤ → ℝ) {b : ℤ → G}
    (hb : Tame b) (hv : Monotone v) (ss : List ℝ) (I : Finset ℤ) (hI : I.card = 2*ss.length) :
    let δ := dyadicTimeScale L n
    let hδ := dyadicTimeScale_pos hL hn
    let htot := dyadicTimeScale_total hL hn l hl₁ hρ'
    let CA := cosetIntermediateConnection (G := G) hr Λ hΛ h₂ h₄ h₆ o δ hδ hρ htot
    let CF := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ htot
    let ℓ := fun i => 1+dist (b i • o) (b (i+1) • o)
    let c := √(4*√(2:ℝ)*(Cmu 1)^2*A*(n*√n/√L)*dyadicEnergyConstant+
      nF*(512*(Cmu 1)^2*((16+16*(1+2*C)^2)*(N:ℝ)*B^2)/r^2))
    let κ := √(16*H^2 + ∫ p, (sampledTimeWeight ρ (timeCentreChain (-1/2) []) p)^2)
    |(ss.map fun s => Gr.twoForm ((cosetTransportConnection CA CF τ n nF).M v b s)).prod I| ≤
      ((I.card:ℝ)^(1/4:ℝ)*c)^I.card*κ^ss.length*∏ i ∈ I, ℓ i := by
  dsimp only
  let δ := dyadicTimeScale L n
  let hδ := dyadicTimeScale_pos hL hn
  let htot := dyadicTimeScale_total hL hn l hl₁ hρ'
  let CA := cosetIntermediateConnection (G := G) hr Λ hΛ h₂ h₄ h₆ o δ hδ hρ htot
  let CF := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ htot
  let cut := fun i : ℤ => dist (b i • o) (b (i+1) • o)
  let fit := fun j : Fin l => 16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ j))+(17/4)*(Λ j)^2
  let A₀ := (16+16*(1+2*C)^2)*(N:ℝ)*B^2
  let S := 4*√(2:ℝ)*(Cmu 1)^2*A*(n*√n/√L)*dyadicEnergyConstant
  let T := nF*(512*(Cmu 1)^2*A₀/r^2)
  let B₀ := ∫ p, (sampledTimeWeight ρ (timeCentreChain (-1/2) []) p)^2
  let c := √(S+T)
  let κ := √(16*H^2+B₀)
  let d := fun i => 1+cut i
  let scale := fun j : Fin l => n*(1+j:ℝ)*√(δ (j+1))
  let D := fun j : Option (Fin l) => j.elim (fun i => T*(cut i)^2)
    (fun j i => scale j*(4*(Cmu 1)^2*fit j/δ j)*(cut i/r)^2)
  let B' := fun j : Option (Fin l) => j.elim B₀ (fun j => 8*H^2*(1+j:ℝ)⁻¹^2)
  let CW := fun j : Option (Fin l) => j.elim CF CA
  let w := fun j : Option (Fin l) => τ*(j.elim nF (fun _ => n))
  have hDn : 0 ≤ dyadicEnergyConstant := tsum_nonneg (by intro i; positivity)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hT : 0 ≤ T := by dsimp only [T,A₀]; positivity
  have hB₀ : 0 ≤ B₀ := integral_nonneg (fun _ => sq_nonneg _)
  have hrep (j : Option (Fin l)) :
      Nonempty (Rep.{uLab} univ (D j) (B' j) (fun s i k => w j*(CW j).M v b s i k)) := by
    cases j with
    | none =>
      obtain ⟨P⟩ := dyadicTerminal_curvature_rep hr hL hn h₂ h₄ o hN hB hC hcutF htr
        hρ hρ' hl₀ hl₁ v hb hv
      let Q := P.rescale (Real.sqrt_ne_zero'.mpr hnF) (τ*nF)
      rw [show (√nF)^2 = nF from Real.sq_sqrt hnF.le] at Q
      refine ⟨Q.weaken (fun i => le_of_eq ?_) ?_⟩
      · dsimp only [T,D,Option.elim,cut,A₀]
        rw [div_pow]
        ring
      · change ((τ*nF/nF)^2)*B₀ ≤ B₀
        rw [mul_div_cancel_right₀ τ hnF.ne']
        have h : τ^2 ≤ 1 := by simpa using (sq_le_sq₀ hτ.1 zero_le_one).mpr hτ.2
        exact mul_le_of_le_one_left hB₀ h
    | some j =>
      obtain ⟨P⟩ := dyadicIntermediate_curvature_rep hr hL hn Λ hΛ h₂ h₄ h₆ o hN hB hcutU hcutD
        hρ hH hmo hρ' hl₁ j v hb hv
      have hs : 0 < scale j := by
        dsimp only [scale]
        exact mul_pos (by positivity) (Real.sqrt_pos.2 (hδ (j+1)))
      let Q := P.rescale (Real.sqrt_ne_zero'.mpr hs) (τ*n)
      rw [show (√(scale j))^2 = scale j from Real.sq_sqrt hs.le] at Q
      refine ⟨Q.weaken (fun i => le_of_eq ?_) ?_⟩
      · change scale j*(4*(Cmu 1)^2*fit j/δ j*(cut i/r)^2) = _
        dsimp only [D,Option.elim]
        ring
      · exact rescaledKernelEnergy_le hn (hδ (j+1)) hτ (show 8*H^2*δ (j+1) ≤ _ from le_rfl)
          (by positivity) j
  have hball (i : ℤ) (_ : i ∈ I) : (∑ j, D j i) ≤ (c*d i)^2 := by
    rw [Fintype.sum_option]
    have h := dyadicColumnEnergy_sum hL hn hr hA l fit hfit (cut i)
    change T*(cut i)^2+(∑ j : Fin l, scale j*(4*(Cmu 1)^2*fit j/δ j)*(cut i/r)^2) ≤ _
    refine (add_le_add le_rfl h).trans ?_
    change T*(cut i)^2+S*(cut i)^2 ≤ _
    rw [mul_pow,show c^2 = S+T from Real.sq_sqrt (add_nonneg hS hT),← add_mul,add_comm T S]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (dist_nonneg) (by dsimp only [d]; linarith) _) (add_nonneg hS hT)
  have hker : (∑ j, B' j) ≤ κ^2 := by
    rw [Fintype.sum_option,show κ^2 = 16*H^2+B₀ from Real.sq_sqrt (by positivity)]
    change B₀+(∑ j : Fin l, 8*H^2*(1+j:ℝ)⁻¹^2) ≤ 16*H^2+B₀
    rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun j : ℕ => (1+(j:ℝ))⁻¹^2)]
    have h := mul_le_mul_of_nonneg_left (invSquare_partial_sum l) (by positivity : 0 ≤ 8*H^2)
    linarith
  exact curvature_wedge_bound_of_reps CW w hb v D B' hrep ss I hI (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    d (fun _ _ => add_nonneg zero_le_one dist_nonneg) hball hker

end Bost.LocallyCompact
