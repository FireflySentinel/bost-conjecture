module

public import Bost.LocallyCompact.CosetTransportAuxiliary
public import Bost.LocallyCompact.CosetTransportContraction
public import Bost.LocallyCompact.CosetConnectionLabels

@[expose] public section

noncomputable section
open Set Metric MeasureTheory

namespace Bost.LocallyCompact

open Bost.An

theorem cosetTransportConnection_respectsCosetLabels {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] {r : ℝ} (hr : 0 < r)
    (Λ : ℕ → ℝ) (hΛ : ∀ j, 0 < Λ j) (h₂ : ∀ z : X, (ball z (2*r)).Finite)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {ρ : ℝ} (hρ : 0 < ρ) {l : ℕ}
    (ht : ρ+(∑ k ∈ Finset.range (l+1), δ k) < 1/8) (τ n W : ℝ) :
    let C := cosetIntermediateConnection (G := G) hr Λ hΛ h₂ h₄ h₆ o δ hδ hρ ht
    let Cf := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ ht
    Conn.RespectsCosetLabels (cosetTransportConnection C Cf τ n W) o := by
  dsimp only
  unfold cosetTransportConnection
  apply Conn.RespectsCosetLabels.weighted
  intro j
  cases j with
  | none =>
    unfold Option.elim cosetTerminalConnection
    exact sampledLayerConnection_respectsCosetLabels _ o _ _ _ _ _ _ _ _ _ _
  | some a =>
    unfold Option.elim cosetIntermediateConnection
    exact sampledLayerConnection_respectsCosetLabels _ o _ _ _ _ _ _ _ _ _ _

theorem dyadicTimeScale_inv_le {L n : ℝ} (hL : 0 < L) (hn : 0 < n) (j : ℕ) :
    (dyadicTimeScale L n j)⁻¹ ≤ n/L := by
  rw [← inv_div]
  change ((2:ℝ)^j*(L/n))⁻¹ ≤ (L/n)⁻¹
  exact (inv_le_inv₀ (dyadicTimeScale_pos hL hn j) (div_pos hL hn)).2
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

theorem dyadicSampledTimeWeight_integral_le {L n ρ U : ℝ} (hL : 0 < L) (hn : 0 < n)
    (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hU : 0 ≤ U) (hmo : ∀ t, Bost.An.Cn.mo ρ t ≤ U)
    {l : ℕ} (hl : dyadicTimeScale L n l ≤ 1/32) :
    let δ := dyadicTimeScale L n
    (∀ j : Fin l, (∫ z, |sampledTimeWeight (δ (j+1))
      (timeCentreChain (-1/2) (futureScales δ ρ l (j+1))) z|) ≤ U) ∧
    (∫ z, |sampledTimeWeight ρ (timeCentreChain (-1/2) []) z|) ≤ U := by
  dsimp only
  let δ := dyadicTimeScale L n
  have hδ := dyadicTimeScale_pos hL hn
  have ht := dyadicTimeScale_total hL hn l hl hρ'
  refine ⟨fun j => ?_,?_⟩
  · let ds := futureScales δ ρ l (j+1)
    have hds := futureScales_pos δ ρ l (j+1) hδ hρ
    have hmeasure : timeCentreChain (-1/2) ds ≤ ENNReal.ofReal U • (volume : Measure ℝ) :=
      timeCentreChain_bound (-1/2) _ (fun e he => hds _ (List.mem_append_left _ he)) ρ U hmo
    exact integral_sampledTimeWeight_abs_le (hδ (j+1)) ds hds (futureScales_window j.isLt hδ ht) hU
      (abs_sampledTimeWeight_le (hδ (j+1)) hU _ hmeasure)
  · let σ := timeCentreChain (-1/2) []
    let : IsProbabilityMeasure σ := timeCentreChain_probability (-1/2) [] (by simp)
    have hsize : ([] : List ℝ).sum+ρ ≤ 1/4 := by simp only [List.sum_nil,zero_add]; linarith
    exact integral_sampledTimeWeight_abs_le hρ [] (by simp) hsize hU
      (sampledTimeWeight_le_of_mollifier_bound hρ hU σ hmo)

theorem exists_dyadicTransportAuxiliary_polynomial {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] {r L ρ U : ℝ} (hr : 0 < r) (hL : 1 ≤ L)
    (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hU : 0 ≤ U) (hmo : ∀ t, Bost.An.Cn.mo ρ t ≤ U)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X) {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    (Λ : ℕ → ℝ) (hΛ : ∀ j, 1 ≤ Λ j) {A : ℝ} (hA : 1 ≤ A) (hΛA : ∀ j, Λ j ≤ A*(1+(j:ℝ))^2) :
    ∃ C : ℝ, ∃ e : ℕ, 0 ≤ C ∧ ∀ {n : ℝ} (hn : 1 ≤ n) {l : ℕ} (hl : dyadicTimeScale L n l ≤ 1/32)
      {τ : ℝ}, τ ∈ Icc 0 1 → ∀ {v : ℤ → ℝ}, Monotone v → ∀ {b : ℤ → G}, Tame b → ∀ s i j m,
      let δ := dyadicTimeScale L n
      let hδ := dyadicTimeScale_pos (zero_lt_one.trans_le hL) (zero_lt_one.trans_le hn)
      let ht := dyadicTimeScale_total (zero_lt_one.trans_le hL) (zero_lt_one.trans_le hn) l hl hρ'
      let Cj := cosetIntermediateConnection (G := G) hr Λ (fun j => zero_lt_one.trans_le (hΛ j)) h₂ h₄ h₆ o δ hδ hρ ht
      let Cf := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ ht
      let T := cosetTransportConnection Cj Cf τ n (n^(9/8:ℝ))
      |T.a v b s i| ≤ C*n^e ∧ |Conn.pd (fun w => T.M w b s i j) m v| ≤ 4*(C*n^e) ∧
        |Conn.pd (fun w => T.beta w b s i) m v| ≤ 4*(C*n^e) := by
  obtain ⟨C,e,hC,hbound⟩ := exists_cosetTransport_auxiliary_le
  let P := C*(1+4*A)^e*(1+(N:ℝ))^6*U*2
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  refine ⟨P,2*e+5,hP,fun {n} hn {l} hl {τ} hτ {v} hv {b} hb s i j m => ?_⟩
  dsimp only
  have hL₀ := zero_lt_one.trans_le hL
  have hn₀ := zero_lt_one.trans_le hn
  let δ := dyadicTimeScale L n
  have hδ := dyadicTimeScale_pos hL₀ hn₀
  have ht := dyadicTimeScale_total hL₀ hn₀ l hl hρ'
  have hlN : (l:ℝ) ≤ n := by
    have hp : (2:ℝ)^l ≤ n := by
      have h : (2:ℝ)^l*(L/n) ≤ 1/32 := hl
      rw [← mul_div_assoc] at h
      have hp' := (div_le_iff₀ hn₀).mp h
      linarith [le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ (2:ℝ)^l) hL]
    exact (by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le : (l:ℝ) ≤ (2:ℝ)^l).trans hp
  let Lcap := A*(1+n)^2
  have hcap : 1 ≤ Lcap := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (le_add_of_nonneg_right hn₀.le))
  have hΛcap (j : Fin l) : Λ j ≤ Lcap :=
    (hΛA j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((by exact_mod_cast j.isLt.le : (j:ℝ) ≤ l).trans hlN)) _)
      (zero_le_one.trans hA))
  have hhδ (j : ℕ) : (δ j)⁻¹ ≤ n := (dyadicTimeScale_inv_le hL₀ hn₀ j).trans (div_le_self hn₀.le hL)
  obtain ⟨hUI,hUF⟩ := dyadicSampledTimeWeight_integral_le hL₀ hn₀ hρ hρ' hU hmo hl
  have h := hbound hr h₂ h₄ h₆ o hN Λ hΛ hcap δ hδ hn hhδ hρ ht hΛcap hU hUI hUF τ n
    (n^(9/8:ℝ)) hv hb s i j m
  have hW : |τ| *((l:ℝ)*|n|+|n^(9/8:ℝ)|) ≤ 2*n^2 := by
    rw [abs_of_nonneg hτ.1,abs_of_nonneg hn₀.le,abs_of_nonneg (Real.rpow_nonneg hn₀.le _)]
    have hp : n^(9/8:ℝ) ≤ n^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    refine (mul_le_of_le_one_left (by positivity) hτ.2).trans ?_
    nlinarith only [hp,mul_le_mul_of_nonneg_right hlN hn₀.le]
  have hLcap : 1+Lcap ≤ (1+4*A)*n^2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity : (0:ℝ) ≤ 1+n) (show 1+n ≤ 2*n by linarith) 2) (zero_le_one.trans hA)
    dsimp only [Lcap]
    nlinarith only [h,one_le_pow₀ hn (n := 2)]
  have hh : C*(1+Lcap)^e*(1+(N:ℝ))^6*n^3*U*(|τ| *((l:ℝ)*|n|+|n^(9/8:ℝ)|)) ≤ P*n^(2*e+5) := by
    calc
      _ ≤ C*((1+4*A)*n^2)^e*(1+(N:ℝ))^6*n^3*U*(2*n^2) := by gcongr
      _ = _ := by
        dsimp only [P]
        rw [mul_pow,← pow_mul,pow_add]
        ring
  exact ⟨h.1.trans hh,h.2.1.trans (by gcongr),h.2.2.trans (by gcongr)⟩

end Bost.LocallyCompact
