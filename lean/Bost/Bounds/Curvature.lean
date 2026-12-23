module

public import Bost.LocallyCompact.CosetDyadicCurvature

@[expose] public section

noncomputable section
open Filter Set Metric MeasureTheory

namespace Bost.Bounds

open Bost.An Bost.An.Cn Bost.LocallyCompact

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

theorem dyadicEnergyConstant_nonneg : 0 ≤ dyadicEnergyConstant :=
  tsum_nonneg fun j => by positivity

theorem curvature_at_exponent {B C ρ H A exponent : ℝ} (hexponent : exponent < 3/2)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hcutU : ∀ t, |deriv (scoreCutoff 0.70 0.75) t| ≤ B)
    (hcutD : ∀ t, |deriv (scoreCutoff 0.55 0.60) t| ≤ B)
    (hcutF : ∀ t, |deriv (scoreCutoff 0.58 0.69) t| ≤ B)
    (htr : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hH : 0 ≤ H) (hmo : ∀ t, mo ρ t ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ {r : ℝ} (hr : 0 < r) (Λ : ℕ → ℝ) (hΛ : ∀ j, 0 < Λ j)
        (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
        (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X) {N : ℕ}
        (_ : ∀ z : X, (ball z (4*r)).ncard ≤ N)
        (_ : ∀ j : ℕ, 16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ j))+(17/4)*(Λ j)^2 ≤ A*r^2*(1+(j:ℝ))^4),
      ∀ᶠ n : ℝ in atTop, ∀ (hL : 0 < L) (hn : 0 < n) {l : ℕ}
        (_ : (1/64:ℝ) ≤ dyadicTimeScale L n l) (hl₁ : dyadicTimeScale L n l ≤ 1/32)
        {τ : ℝ} (_ : τ ∈ Icc (0:ℝ) 1) (v : ℤ → ℝ) {b : ℤ → G} (_ : Tame b) (_ : Monotone v)
        (ss : List ℝ) (I : Finset ℤ) (_ : I.card = 2*ss.length),
        let δ := dyadicTimeScale L n
        let hδ := dyadicTimeScale_pos hL hn
        let htot := dyadicTimeScale_total hL hn l hl₁ hρ'
        let CA := cosetIntermediateConnection (G := G) hr Λ hΛ h₂ h₄ h₆ o δ hδ hρ htot
        let CF := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ htot
        |(ss.map fun s => Gr.twoForm ((cosetTransportConnection CA CF τ n (n^exponent)).M v b s)).prod I|
          ≤ (K*ε*n^(3/4:ℝ)*(I.card:ℝ)^(1/4:ℝ))^I.card * ∏ i ∈ I, (1+dist (b i • o) (b (i+1) • o)) := by
  set B₀ := ∫ p, (sampledTimeWeight ρ (timeCentreChain (-1/2) []) p)^2 with hB₀
  set κ := √(16*H^2+B₀) with hκ
  refine ⟨√κ, Real.sqrt_nonneg _, fun ε hε => ?_⟩
  set K₁ := 4*√(2:ℝ)*(Cmu 1)^2*A*dyadicEnergyConstant with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have := dyadicEnergyConstant_nonneg
    have := Cmu_nonneg 1
    positivity
  have hε2 : 0 < ε^2 := by positivity
  filter_upwards [eventually_ge_atTop ((2*K₁/ε^2)^2+1)] with L hL0
  intro r hr Λ hΛ h₂ h₄ h₆ o N hN hfit
  set K₂ := 512*(Cmu 1)^2*((16+16*(1+2*C)^2)*(N:ℝ)*B^2)/r^2 with hK₂
  have hlim : Tendsto (fun n : ℝ => n^(3/2-exponent)) atTop atTop := tendsto_rpow_atTop (sub_pos.2 hexponent)
  filter_upwards [hlim.eventually_ge_atTop (2*K₂/ε^2)] with n hn38
  intro hL hn l hl₀ hl₁ τ hτ v b hb hv ss I hI
  have h := dyadicTransport_curvature_wedge (G := G) hr hL hn Λ hΛ h₂ h₄ h₆ o hN hB hC hcutU hcutD
    hcutF htr hρ hH hmo hρ' hl₀ hl₁ hA (fun j => hfit j) hτ (Real.rpow_pos_of_pos hn exponent) v hb hv
    ss I hI
  dsimp only at h ⊢
  refine h.trans ?_
  have hsL : 2*K₁/ε^2 ≤ √L := by
    rw [Real.le_sqrt (by positivity) (by linarith [sq_nonneg (2*K₁/ε^2)])]
    linarith
  have hsL0 : 0 < √L := Real.sqrt_pos.2 hL
  have h1 : K₁/√L ≤ ε^2/2 := by
    rw [div_le_iff₀ hsL0]
    have := mul_le_mul_of_nonneg_left hsL (by positivity : (0:ℝ) ≤ ε^2/2)
    calc K₁ = ε^2/2*(2*K₁/ε^2) := by field_simp
      _ ≤ _ := this
  have h2 : K₂ ≤ ε^2/2*n^(3/2-exponent) := by
    have := mul_le_mul_of_nonneg_left hn38 (by positivity : (0:ℝ) ≤ ε^2/2)
    calc K₂ = ε^2/2*(2*K₂/ε^2) := by field_simp
      _ ≤ _ := this
  have hn32 : n*√n = n^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn.le (by norm_num)]
    norm_num
  have hnPower : n^exponent*n^(3/2-exponent) = n^(3/2:ℝ) := by
    rw [← Real.rpow_add hn]
    congr 1
    ring
  have hin : 4*√(2:ℝ)*(Cmu 1)^2*A*(n*√n/√L)*dyadicEnergyConstant +
      n^exponent*(512*(Cmu 1)^2*((16+16*(1+2*C)^2)*(N:ℝ)*B^2)/r^2) ≤ (ε*n^(3/4:ℝ))^2 := by
    have e1 : 4*√(2:ℝ)*(Cmu 1)^2*A*(n*√n/√L)*dyadicEnergyConstant = K₁/√L*n^(3/2:ℝ) := by
      rw [hn32, hK₁]
      ring
    have e2 : n^exponent*(512*(Cmu 1)^2*((16+16*(1+2*C)^2)*(N:ℝ)*B^2)/r^2) = n^exponent*K₂ := rfl
    have e3 : (ε*n^(3/4:ℝ))^2 = ε^2*n^(3/2:ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (n^(3/4:ℝ)) 2, ← Real.rpow_mul hn.le]
      norm_num
    have hp : 0 ≤ n^(3/2:ℝ) := by positivity
    have hp' : 0 ≤ n^exponent := by positivity
    rw [e1, e2, e3]
    have := mul_le_mul_of_nonneg_left h2 hp'
    rw [← hnPower] at ⊢
    nlinarith [mul_le_mul_of_nonneg_right h1 hp]
  have hc : √(4*√(2:ℝ)*(Cmu 1)^2*A*(n*√n/√L)*dyadicEnergyConstant +
      n^exponent*(512*(Cmu 1)^2*((16+16*(1+2*C)^2)*(N:ℝ)*B^2)/r^2)) ≤ ε*n^(3/4:ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, hin⟩
  have hκm : κ^ss.length = √κ^I.card := by
    rw [hI, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _)]
  rw [hκm]
  have hprod : 0 ≤ ∏ i ∈ I, (1+dist (b i • o) (b (i+1) • o)) :=
    Finset.prod_nonneg fun i _ => by positivity
  calc ((I.card:ℝ)^(1/4:ℝ)*√(4*√(2:ℝ)*(Cmu 1)^2*A*(n*√n/√L)*dyadicEnergyConstant +
          n^exponent*(512*(Cmu 1)^2*((16+16*(1+2*C)^2)*(N:ℝ)*B^2)/r^2)))^I.card * √κ^I.card *
        ∏ i ∈ I, (1+dist (b i • o) (b (i+1) • o))
      ≤ ((I.card:ℝ)^(1/4:ℝ)*(ε*n^(3/4:ℝ)))^I.card * √κ^I.card *
        ∏ i ∈ I, (1+dist (b i • o) (b (i+1) • o)) := by
        gcongr
    _ = _ := by
        rw [← mul_pow]
        ring_nf

theorem curvature {B C ρ H A : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hcutU : ∀ t, |deriv (scoreCutoff 0.70 0.75) t| ≤ B)
    (hcutD : ∀ t, |deriv (scoreCutoff 0.55 0.60) t| ≤ B)
    (hcutF : ∀ t, |deriv (scoreCutoff 0.58 0.69) t| ≤ B)
    (htr : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hH : 0 ≤ H) (hmo : ∀ t, mo ρ t ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ {r : ℝ} (hr : 0 < r) (Λ : ℕ → ℝ) (hΛ : ∀ j, 0 < Λ j)
        (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
        (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X) {N : ℕ}
        (_ : ∀ z : X, (ball z (4*r)).ncard ≤ N)
        (_ : ∀ j : ℕ, 16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ j))+(17/4)*(Λ j)^2 ≤ A*r^2*(1+(j:ℝ))^4),
      ∀ᶠ n : ℝ in atTop, ∀ (hL : 0 < L) (hn : 0 < n) {l : ℕ}
        (_ : (1/64:ℝ) ≤ dyadicTimeScale L n l) (hl₁ : dyadicTimeScale L n l ≤ 1/32)
        {τ : ℝ} (_ : τ ∈ Icc (0:ℝ) 1) (v : ℤ → ℝ) {b : ℤ → G} (_ : Tame b) (_ : Monotone v)
        (ss : List ℝ) (I : Finset ℤ) (_ : I.card = 2*ss.length),
        let δ := dyadicTimeScale L n
        let hδ := dyadicTimeScale_pos hL hn
        let htot := dyadicTimeScale_total hL hn l hl₁ hρ'
        let CA := cosetIntermediateConnection (G := G) hr Λ hΛ h₂ h₄ h₆ o δ hδ hρ htot
        let CF := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ htot
        |(ss.map fun s => Gr.twoForm ((cosetTransportConnection CA CF τ n (n^(9/8:ℝ))).M v b s)).prod I|
          ≤ (K*ε*n^(3/4:ℝ)*(I.card:ℝ)^(1/4:ℝ))^I.card * ∏ i ∈ I, (1+dist (b i • o) (b (i+1) • o)) :=
  curvature_at_exponent (G := G) (X := X) (by norm_num : (9/8:ℝ) < 3/2)
    hB hC hA hcutU hcutD hcutF htr hρ hρ' hH hmo

end Bost.Bounds
