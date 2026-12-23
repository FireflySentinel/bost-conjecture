module

public import Bost.LocallyCompact.CosetTransportContraction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section
open Set Metric Filter MeasureTheory
open scoped ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G : Type*} [Group G]

theorem beta_cosetTransportConnection {l : ℕ} (C : Fin l → Conn G) (Cf : Conn G)
    (τ n N : ℝ) (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (s : ℝ) (i : ℤ) :
    (cosetTransportConnection C Cf τ n N).beta v b s i =
      τ*(n*(∑ j, (C j).beta v b s i)+N*Cf.beta v b s i) := by
  simp_rw [Scalar.beta_fin _ hb]
  simp only [cosetTransportConnection,Conn.curvature_weighted _ _ hb]
  rw [Finset.sum_comm,Fintype.sum_option]
  simp only [Option.elim,← Finset.mul_sum,mul_neg,Finset.sum_neg_distrib]
  ring

theorem cosetTransport_beta_integral_le {l : ℕ} (C : Fin l → Conn G) (Cf : Conn G)
    {τ n N : ℝ} (hτ : 0 ≤ τ) (hn : 0 ≤ n) (hN : 0 ≤ N)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (i : ℤ) (s₀ s₁ : ℝ)
    (Mj : Fin l → ℝ) (Mf : ℝ)
    (hj : ∀ j s, |(C j).beta v b s i| ≤ Mj j) (hf : ∀ s, |Cf.beta v b s i| ≤ Mf) :
    let A := τ*(n*(∑ j, Mj j)+N*Mf)
    (∀ s, |(cosetTransportConnection C Cf τ n N).beta v b s i| ≤ A) ∧
      |∫ s in s₀..s₁, (cosetTransportConnection C Cf τ n N).beta v b s i| ≤ A*|s₁-s₀| := by
  dsimp only
  have h (s : ℝ) : |(cosetTransportConnection C Cf τ n N).beta v b s i| ≤ τ*(n*(∑ j, Mj j)+N*Mf) := by
    rw [beta_cosetTransportConnection C Cf τ n N v hb s i,abs_mul,abs_of_nonneg hτ]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hτ
    · rw [abs_mul,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => hj j s)) hn
    · rw [abs_mul,abs_of_nonneg hN]
      exact mul_le_mul_of_nonneg_left (hf s) hN
  refine ⟨h,?_⟩
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s₀) (b := s₁) (f := fun s => (cosetTransportConnection C Cf τ n N).beta v b s i)
    (fun s _ => by rw [Real.norm_eq_abs]; exact h s)

theorem eventually_dyadicLayerSum_le_rpow {L ν : ℝ} (hL : 1 ≤ L) (hν : 0 < ν) :
    ∀ᶠ n : ℝ in atTop, ∀ l : ℕ, dyadicTimeScale L n l ≤ 1/32 →
      (∑ j : Fin l, (1+(j:ℝ))^4) ≤ n^ν := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlittle := (isLittleO_log_rpow_rpow_atTop 5 hν).bound
    (pow_pos hlog 5)
  filter_upwards [eventually_ge_atTop (1:ℝ),hlittle] with n hn hpow
  intro l hl
  have hn₀ := zero_lt_one.trans_le hn
  have hpos : 0 < (2:ℝ)^l := by positivity
  have he : (2:ℝ)^l ≤ n := by
    have hh : (2:ℝ)^l*L/n ≤ 1/32 := by simpa only [dyadicTimeScale,mul_div_assoc] using hl
    have h := (div_le_iff₀ hn₀).mp hh
    have hp : (2:ℝ)^l ≤ (2:ℝ)^l*L := le_mul_of_one_le_right hpos.le hL
    linarith
  have hlog' := (Real.log_le_log_iff hpos hn₀).mpr he
  rw [Real.log_pow] at hlog'
  have hl' : (l:ℝ) ≤ Real.log n/Real.log 2 := (le_div_iff₀ hlog).mpr hlog'
  have hh : (∑ j : Fin l, (1+(j:ℝ))^4) ≤ (l:ℝ)^5 := by
    calc
      _ ≤ ∑ _ : Fin l, (l:ℝ)^4 := Finset.sum_le_sum fun j _ => by
        have hj : (j:ℝ)+1 ≤ l := by exact_mod_cast (show j.val+1 ≤ l from j.isLt)
        exact pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have hpow' : (Real.log n)^5 ≤ (Real.log 2)^5*n^ν := by
    rw [← Real.rpow_natCast (Real.log n) 5]
    exact (le_abs_self _).trans (by
      simpa only [Nat.cast_ofNat,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hn₀.le _)] using hpow)
  exact hh.trans ((pow_le_pow_left₀ (Nat.cast_nonneg l) hl' 5).trans (by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hlog 5)).mpr (hpow'.trans_eq (mul_comm _ _))))

theorem eventually_dyadicLayerSum_le {L : ℝ} (hL : 1 ≤ L) :
    ∀ᶠ n : ℝ in atTop, ∀ l : ℕ, dyadicTimeScale L n l ≤ 1/32 →
      (∑ j : Fin l, (1+(j:ℝ))^4) ≤ n^(1/8:ℝ) :=
  eventually_dyadicLayerSum_le_rpow hL (by norm_num : (0:ℝ) < 1/8)

variable {X : Type*} [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

theorem eventually_dyadicTransport_beta_le_rpow {r L ν : ℝ} (hr : 0 < r) (hL : 1 ≤ L) (hν : 0 < ν)
    (Λ : ℕ → ℝ) (hΛ : ∀ j, 0 < Λ j)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X)
    {N₀ : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N₀)
    {B C D F : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hcutU : ∀ t, |deriv (scoreCutoff 0.70 0.75) t| ≤ B)
    (hcutD : ∀ t, |deriv (scoreCutoff 0.55 0.60) t| ≤ B)
    (hcut : ∀ t, |deriv (scoreCutoff 0.58 0.69) t| ≤ B)
    (htr : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hmo : ∀ t, mo ρ t ≤ D)
    (hfit : ∀ j : ℕ, 16*(N₀:ℝ)*B^2*Real.exp (-(0.05*Λ j))+(17/4)*(Λ j)^2 ≤ F*(1+(j:ℝ))^4) :
    ∀ᶠ n : ℝ in atTop, ∀ (hn : 0 < n) (l : ℕ)
      (_hl₀ : (1/64:ℝ) ≤ dyadicTimeScale L n l) (hl₁ : dyadicTimeScale L n l ≤ 1/32),
      let δ := dyadicTimeScale L n
      let hδ := dyadicTimeScale_pos (zero_lt_one.trans_le hL) hn
      let htot := dyadicTimeScale_total (zero_lt_one.trans_le hL) hn l hl₁ hρ'
      let Cj := cosetIntermediateConnection (G := G) hr Λ hΛ h₂ h₄ h₆ o δ hδ hρ htot
      let Cf := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ htot
      let M := (256*D*(Cmu 1)^2*F+128*D*(Cmu 1)^2*((16+16*(1+2*C)^2)*(N₀:ℝ)*B^2))*n^(1+ν)
      ∀ (τ : ℝ), 0 ≤ τ → τ ≤ 1 → ∀ (v : ℤ → ℝ) (b : ℤ → G), Tame b → Monotone v →
        ∀ (i : ℤ) (s₀ s₁ : ℝ),
          |(cosetTransportConnection Cj Cf τ n (n^(1+ν))).beta v b s₀ i| ≤ M ∧
          |∫ s in s₀..s₁, (cosetTransportConnection Cj Cf τ n (n^(1+ν))).beta v b s i| ≤ M*|s₁-s₀| := by
  filter_upwards [eventually_dyadicLayerSum_le_rpow hL hν] with n hsum
  intro hn l hl₀ hl₁
  dsimp only
  intro τ hτ hτ₁ v b hb hv i s₀ s₁
  let A := 256*D*(Cmu 1)^2*F
  let Mf := 128*D*(Cmu 1)^2*((16+16*(1+2*C)^2)*(N₀:ℝ)*B^2)
  let Mj := fun j : Fin l => A*(1+(j:ℝ))^4
  let hL' := zero_lt_one.trans_le hL
  let δ := dyadicTimeScale L n
  let hδ := dyadicTimeScale_pos hL' hn
  let ht := dyadicTimeScale_total hL' hn l hl₁ hρ'
  let Cj := cosetIntermediateConnection (G := G) hr Λ hΛ h₂ h₄ h₆ o δ hδ hρ ht
  let Cf := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ ht
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hMf : 0 ≤ Mf := by dsimp only [Mf]; positivity
  have hMj (j : Fin l) (s : ℝ) : |(Cj j).beta v b s i| ≤ Mj j := by
    refine (dyadicIntermediate_beta_le hr hL' hn Λ hΛ h₂ h₄ h₆ o hN hB hcutU hcutD hρ hD hmo hρ' hl₁ j v hb hv s i).trans ?_
    exact (mul_le_mul_of_nonneg_left (hfit j) (show 0 ≤ 256*D*(Cmu 1)^2 by positivity)).trans_eq (by
      change 256*D*(Cmu 1)^2*(F*(1+(j:ℝ))^4) = A*(1+(j:ℝ))^4
      dsimp only [A]
      ring)
  have hMf' (s : ℝ) : |Cf.beta v b s i| ≤ Mf := dyadicTerminal_beta_le hr hL' hn h₂ h₄ o hN hB hC hD
    hcut htr hρ hρ' hmo hl₀ hl₁ v hb hv s i
  have h := cosetTransport_beta_integral_le Cj Cf hτ hn.le (Real.rpow_nonneg hn.le (1+ν)) v hb i s₀ s₁ Mj Mf hMj hMf'
  have hsum' : (∑ j, Mj j) ≤ A*n^ν := by
    simp only [Mj,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum l hl₁) hA
  have hM : τ*(n*(∑ j, Mj j)+n^(1+ν)*Mf) ≤ (A+Mf)*n^(1+ν) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsum' hn.le) le_rfl) hτ).trans ?_
    have he : n*(A*n^ν) = A*n^(1+ν) := by
      calc
        _ = A*(n^(1:ℝ)*n^ν) := by rw [Real.rpow_one,mul_left_comm]
        _ = _ := by rw [← Real.rpow_add hn]
    rw [he]
    have hh : A*n^(1+ν)+n^(1+ν)*Mf = (A+Mf)*n^(1+ν) := by ring
    rw [hh]
    exact mul_le_of_le_one_left (by positivity) hτ₁
  exact ⟨(h.1 s₀).trans hM,h.2.trans (mul_le_mul_of_nonneg_right hM (abs_nonneg _))⟩

theorem eventually_dyadicTransport_beta_le {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L)
    (Λ : ℕ → ℝ) (hΛ : ∀ j, 0 < Λ j)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X)
    {N₀ : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N₀)
    {B C D F : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hcutU : ∀ t, |deriv (scoreCutoff 0.70 0.75) t| ≤ B)
    (hcutD : ∀ t, |deriv (scoreCutoff 0.55 0.60) t| ≤ B)
    (hcut : ∀ t, |deriv (scoreCutoff 0.58 0.69) t| ≤ B)
    (htr : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hmo : ∀ t, mo ρ t ≤ D)
    (hfit : ∀ j : ℕ, 16*(N₀:ℝ)*B^2*Real.exp (-(0.05*Λ j))+(17/4)*(Λ j)^2 ≤ F*(1+(j:ℝ))^4) :
    ∀ᶠ n : ℝ in atTop, ∀ (hn : 0 < n) (l : ℕ)
      (_hl₀ : (1/64:ℝ) ≤ dyadicTimeScale L n l) (hl₁ : dyadicTimeScale L n l ≤ 1/32),
      let δ := dyadicTimeScale L n
      let hδ := dyadicTimeScale_pos (zero_lt_one.trans_le hL) hn
      let htot := dyadicTimeScale_total (zero_lt_one.trans_le hL) hn l hl₁ hρ'
      let Cj := cosetIntermediateConnection (G := G) hr Λ hΛ h₂ h₄ h₆ o δ hδ hρ htot
      let Cf := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ htot
      let M := (256*D*(Cmu 1)^2*F+128*D*(Cmu 1)^2*((16+16*(1+2*C)^2)*(N₀:ℝ)*B^2))*n^(9/8:ℝ)
      ∀ (τ : ℝ), 0 ≤ τ → τ ≤ 1 → ∀ (v : ℤ → ℝ) (b : ℤ → G), Tame b → Monotone v →
        ∀ (i : ℤ) (s₀ s₁ : ℝ),
          |(cosetTransportConnection Cj Cf τ n (n^(9/8:ℝ))).beta v b s₀ i| ≤ M ∧
          |∫ s in s₀..s₁, (cosetTransportConnection Cj Cf τ n (n^(9/8:ℝ))).beta v b s i| ≤ M*|s₁-s₀| := by
  have h := eventually_dyadicTransport_beta_le_rpow (G := G) hr hL (ν := 1/8) (by norm_num)
    Λ hΛ h₂ h₄ h₆ o hN hB hC hD hF hcutU hcutD hcut htr hρ hρ' hmo hfit
  simpa only [show (1:ℝ)+1/8 = 9/8 by norm_num] using h

end Bost.LocallyCompact
