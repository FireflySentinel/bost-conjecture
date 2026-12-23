module

public import Bost.LocallyCompact.CosetTransportVelocity
public import Bost.LocallyCompact.CosetTransportAuxiliaryDyadic

@[expose] public section

noncomputable section
open Filter Set Metric MeasureTheory

namespace Bost.Bounds

open Bost.An Bost.An.Cn Bost.LocallyCompact

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

theorem regularity {r L ρ B C D F A : ℝ} (hr : 0 < r) (hL : 1 ≤ L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hF : 0 ≤ F) (hA : 1 ≤ A)
    (hcutU : ∀ t, |deriv (scoreCutoff 0.70 0.75) t| ≤ B)
    (hcutD : ∀ t, |deriv (scoreCutoff 0.55 0.60) t| ≤ B)
    (hcut : ∀ t, |deriv (scoreCutoff 0.58 0.69) t| ≤ B)
    (htr : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hmo : ∀ t, mo ρ t ≤ D)
    (Λ : ℕ → ℝ) (hΛ : ∀ j, 1 ≤ Λ j) (hΛA : ∀ j, Λ j ≤ A*(1+(j:ℝ))^2)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    (hfit : ∀ j : ℕ, 16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ j))+(17/4)*(Λ j)^2 ≤ F*(1+(j:ℝ))^4) :
    ∃ K : ℝ, ∃ e : ℕ, 0 ≤ K ∧ ∀ᶠ n : ℝ in atTop, ∀ (hn : 0 < n) (l : ℕ)
      (_ : (1/64:ℝ) ≤ dyadicTimeScale L n l) (hl₁ : dyadicTimeScale L n l ≤ 1/32)
      (τ : ℝ), τ ∈ Icc (0:ℝ) 1 → ∀ (v : ℤ → ℝ) (b : ℤ → G), Tame b → Monotone v →
      ∀ (i j m : ℤ) (s s₀ s₁ : ℝ),
      let δ := dyadicTimeScale L n
      let hδ := dyadicTimeScale_pos (zero_lt_one.trans_le hL) hn
      let htot := dyadicTimeScale_total (zero_lt_one.trans_le hL) hn l hl₁ hρ'
      let Cj := cosetIntermediateConnection (G := G) hr Λ (fun j => zero_lt_one.trans_le (hΛ j))
        h₂ h₄ h₆ o δ hδ hρ htot
      let Cf := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ htot
      let T := cosetTransportConnection Cj Cf τ n (n^(9/8:ℝ))
      |T.beta v b s i| ≤ K*n^(9/8:ℝ) ∧
      |∫ s in s₀..s₁, T.beta v b s i| ≤ K*n^(9/8:ℝ)*|s₁-s₀| ∧
      |T.a v b s i| ≤ K*n^e ∧ |Conn.pd (fun w => T.M w b s i j) m v| ≤ K*n^e ∧
      |Conn.pd (fun w => T.beta w b s i) m v| ≤ K*n^e := by
  obtain ⟨P, e, hP, hpoly⟩ := exists_dyadicTransportAuxiliary_polynomial (G := G) hr hL hρ hρ' hD hmo
    h₂ h₄ h₆ o hN Λ hΛ hA hΛA
  have hbeta := eventually_dyadicTransport_beta_le (G := G) hr hL Λ (fun j => zero_lt_one.trans_le (hΛ j))
    h₂ h₄ h₆ o hN hB hC hD hF hcutU hcutD hcut htr hρ hρ' hmo hfit
  set M₀ := 256*D*(Cmu 1)^2*F+128*D*(Cmu 1)^2*((16+16*(1+2*C)^2)*(N:ℝ)*B^2) with hM₀
  have hM₀0 : 0 ≤ M₀ := by
    have := Cmu_nonneg 1
    positivity
  refine ⟨max M₀ (4*P), e, le_max_of_le_left hM₀0, ?_⟩
  filter_upwards [hbeta, eventually_ge_atTop 1] with n hbn hn1
  intro hn l hl₀ hl₁ τ hτ v b hb hv i j m s s₀ s₁
  have h1 := hbn hn l hl₀ hl₁ τ hτ.1 hτ.2 v b hb hv i s s₁
  have h2 := hbn hn l hl₀ hl₁ τ hτ.1 hτ.2 v b hb hv i s₀ s₁
  have h3 := hpoly hn1 hl₁ hτ hv hb s i j m
  dsimp only at h1 h2 h3 ⊢
  have hn98 : 0 ≤ n^(9/8:ℝ) := by positivity
  have hne : 0 ≤ n^e := by positivity
  have hK1 : M₀ ≤ max M₀ (4*P) := le_max_left _ _
  have hK2 : 4*P ≤ max M₀ (4*P) := le_max_right _ _
  have hP4 : P ≤ 4*P := by linarith
  refine ⟨h1.1.trans (mul_le_mul_of_nonneg_right hK1 hn98),
    h2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 hn98) (abs_nonneg _)),
    h3.1.trans ?_, h3.2.1.trans ?_, h3.2.2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (hP4.trans hK2) hne
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hK2 hne
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hK2 hne

end Bost.Bounds
