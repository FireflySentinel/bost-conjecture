module

public import Bost.LocallyCompact.CosetInitialTransport
public import Bost.LocallyCompact.WeightedPathConnection

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

def cosetTerminalConnection {r : ℝ} (hr : 0 < r) (h₂ : ∀ x : X, (ball x (2*r)).Finite) (o : X)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {ρ : ℝ} (hρ : 0 < ρ) {l : ℕ}
    (htotal : ρ+(∑ i ∈ Finset.range (l+1), δ i) < 1/8) : Conn G :=
  sampledLayerConnection ((CosetSpatialField.terminalField (G := G) hr h₂).pullback o)
    terminalPair terminalPair_smul hρ [] (by simp) (by
      have h := Finset.sum_nonneg (s := Finset.range (l+1)) (fun i _ => (hδ i).le)
      simp only [List.sum_nil,zero_add]
      linarith)
    (cdf δ l) (cdf_smooth hδ l) (cdf_dist' hδ l) (cdf_window le_rfl hδ hρ htotal)

def cosetTerminalVector (o : X) (r : ℝ) (δ : ℕ → ℝ) (l : ℕ) (ρ : ℝ)
    (v : ℤ → ℝ) (b : ℤ → G) (s : ℝ) (x : X) : ℝ :=
  ∫ t, centreSelect r ((avg (cdf δ l) v b t).mapDomain (· • o)) x ∂timeSample ρ (s-1/2)

def cosetTransportConnection {l : ℕ} (C : Fin l → Conn G) (Cf : Conn G)
    (τ n N : ℝ) : Conn G :=
  Conn.weighted (fun j : Option (Fin l) => j.elim Cf C) (fun j => τ*(j.elim N (fun _ => n)))

theorem theta_cosetTransportConnection {l : ℕ} (C : Fin l → Conn G) (Cf : Conn G)
    (τ n N : ℝ) (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (s : ℝ) :
    (cosetTransportConnection C Cf τ n N).theta v b s =
      -τ*(n*(∑ j, -(C j).theta v b s)+N*(-Cf.theta v b s)) := by
  rw [cosetTransportConnection,Conn.theta_weighted _ _ hb]
  rw [Fintype.sum_option]
  simp only [Option.elim, Finset.sum_neg_distrib,← Finset.mul_sum]
  ring

private theorem centreSelect_abs_le_one {r : ℝ} (hr : 0 < r) (h₂ : ∀ z : X, (ball z (2*r)).Finite)
    (P : X →₀ ℝ) (x : X) : |centreSelect r P x| ≤ 1 := by
  obtain ⟨S,hS⟩ := centreScore_finite_support hr P.support h₂
  have hzero (y : X) (hy : y ∉ S) : centreSelect r P y = 0 := by
    apply centreSelect_zero
    rw [hS P Subset.rfl y hy]
    norm_num
  by_cases hx : x ∈ S
  · rw [abs_of_nonneg (centreSelect_nonneg ..)]
    refine (Finset.single_le_sum (f := centreSelect r P) (fun y _ => centreSelect_nonneg r P y) hx).trans ?_
    rw [← finsum_eq_sum_of_support_subset _ (fun y hy => by by_contra hn; exact hy (hzero y hn))]
    exact centreSelect_sum_le r P
  · rw [show centreSelect r P x = 0 from hzero x hx]
    simp

omit [IsIsometricSMul G X] in
theorem cosetTerminalScore_lipschitz {r : ℝ} (hr : 0 < r) (h₂ : ∀ x : X, (ball x (2*r)).Finite) (o : X)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {l : ℕ} (hl : (1/64:ℝ) ≤ δ l)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (hv : Monotone v) (s t : ℝ) :
    let q := fun u => cosetScoreMaximum r ((avg (cdf δ l) v b u).mapDomain (· • o))
    |q t-q s| ≤ 64*Cmu 1*|t-s| := by
  dsimp only
  have hinv : (δ l)⁻¹ ≤ (64:ℝ) :=
    ((inv_le_inv₀ (hδ l) (by norm_num : 0 < (1/64:ℝ))).mpr hl).trans_eq (by norm_num)
  have hcoef : (δ l)⁻¹*Cmu 1*|t-s| ≤ 64*Cmu 1*|t-s| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (Cmu_nonneg 1)) (abs_nonneg _)
  cases l with
  | zero =>
    rw [cdf_zero]
    exact (cosetScoreMaximum_cv_lipschitz hr h₂ o hb v hv heav_dist (hδ 0) s t).trans hcoef
  | succ j =>
    rw [cdf_succ]
    exact (cosetScoreMaximum_cv_lipschitz hr h₂ o hb v hv (cdf_dist' hδ j) (hδ (j+1)) s t).trans hcoef

omit [IsIsometricSMul G X] in
theorem cosetTransport_endpoint {r : ℝ} (hr : 0 < r) (h₂ : ∀ z : X, (ball z (2*r)).Finite)
    (o : X) {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {ρ : ℝ} (hρ : 0 < ρ) {l : ℕ}
    (hl : (1/64:ℝ) ≤ δ l) (hρsmall : (64*Cmu 1)*(2*ρ) ≤ 0.01) {s₀ s₁ : ℝ} (hspan : s₀+ρ ≤ s₁) :
    let q := fun u => cosetScoreMaximum r ((avg (cdf δ l) v b u).mapDomain (· • o))
    (if min (q (s₀-1/2)) (q (s₁-1/2)) ≤ 0.72 then ρ/5 else 0) ≤
      ∫ s in s₀..s₁, 1/5-cosetLayerPotential o r δ ρ l l v b s := by
  dsimp only
  let q := fun u => cosetScoreMaximum r ((avg (cdf δ l) v b u).mapDomain (· • o))
  have hqc : Continuous q := by
    simpa only [q,zero_add] using continuous_cosetScoreMaximum hr o h₂ hb v hv (cdf_dist' hδ l) (cdf_smooth hδ l) 0
  have hq (t : ℝ) : q t ≤ 1 := (cosetScoreMaximum_mem_Icc hr o h₂ _
    (isProb_mapDomain (· • o) (avg_prob hb (cdf_dist' hδ l) hv t))).2
  have hLip := cosetTerminalScore_lipschitz hr h₂ o δ hδ hl v hb hv
  have hEnd := integral_terminalScoreLoss hρ (mul_nonneg (by norm_num) (Cmu_nonneg 1))
    hρsmall hqc hq hLip hspan
  have hLoss : terminalScoreLoss ρ q = fun s => 1/5-cosetLayerPotential o r δ ρ l l v b s :=
    funext (terminalScoreLoss_eq_potential o r δ hρ l v b)
  rw [hLoss] at hEnd
  exact hEnd

omit [IsIsometricSMul G X] in
theorem cosetTransport_endpoint_nonneg {r : ℝ} (hr : 0 < r) (h₂ : ∀ z : X, (ball z (2*r)).Finite)
    (o : X) {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {ρ : ℝ} (hρ : 0 < ρ) (l : ℕ) {s₀ s₁ : ℝ} (hab : s₀ ≤ s₁) :
    0 ≤ ∫ s in s₀..s₁, 1/5-cosetLayerPotential o r δ ρ l l v b s := by
  let q := fun u => cosetScoreMaximum r ((avg (cdf δ l) v b u).mapDomain (· • o))
  have hqc : Continuous q := by
    simpa only [q,zero_add] using continuous_cosetScoreMaximum hr o h₂ hb v hv (cdf_dist' hδ l) (cdf_smooth hδ l) 0
  have hq (t : ℝ) : q t ≤ 1 := (cosetScoreMaximum_mem_Icc hr o h₂ _
    (isProb_mapDomain (· • o) (avg_prob hb (cdf_dist' hδ l) hv t))).2
  refine intervalIntegral.integral_nonneg hab fun s _ => ?_
  rw [← terminalScoreLoss_eq_potential o r δ hρ l v b s]
  exact terminalScoreLoss_nonneg hρ hqc hq s

theorem cosetTerminal_displacement {r : ℝ} (hr : 0 < r) (h₂ : ∀ z : X, (ball z (2*r)).Finite)
    (o : X) {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {ρ : ℝ} (hρ : 0 < ρ) (l : ℕ)
    (htotal : ρ+(∑ i ∈ Finset.range (l+1), δ i) < 1/8) {s₀ s₁ : ℝ} (hab : s₀ ≤ s₁) :
    let Cf := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ htotal
    let π := cosetTerminalVector o r δ l ρ v b
    let J := ∫ t, (deriv (mo ρ) t)^2/(mo ρ t)
    (∑ᶠ x, (π s₁ x-π s₀ x)^2) ≤ J*(s₁-s₀)*(∫ s in s₀..s₁, -Cf.theta v b s) := by
  dsimp only
  let Cf := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ htotal
  let π := cosetTerminalVector o r δ l ρ v b
  let F := (CosetSpatialField.terminalField (G := G) hr h₂).pullback o
  have hChart : ∃ T : Finset X, ∀ t (i : X), i ∉ T → F.Y (avg (cdf δ l) v b t) i = 0 := by
    obtain ⟨T,hT⟩ := Y_labels F hb
    exact ⟨T,fun t i hi => (hT i hi _ _ _ 0).1⟩
  obtain ⟨T,hT'⟩ := hChart
  have hρ₀ : ρ ≤ 1/4 := by
    linarith [Finset.sum_nonneg (s := Finset.range (l+1)) (fun i _ => (hδ i).le)]
  have hkin := terminalLayer_theta_displacement F hρ hρ₀ _ (cdf_smooth hδ l) (cdf_dist' hδ l)
    (cdf_window le_rfl hδ hρ htotal) v hb T hT' (by norm_num : (0:ℝ) ≤ 1)
    (fun t i => centreSelect_abs_le_one hr h₂ _ i) hab
  change (∑ i : T, (π s₁ i.1-π s₀ i.1)^2) ≤ _ at hkin
  have hfin : (∑ᶠ x, (π s₁ x-π s₀ x)^2) = ∑ i : T, (π s₁ i.1-π s₀ i.1)^2 := by
    rw [Finset.sum_coe_sort (f := fun x => (π s₁ x-π s₀ x)^2)]
    refine finsum_eq_sum_of_support_subset _ (fun x hx => ?_)
    by_contra h
    have hz (s : ℝ) : π s x = 0 := by
      unfold π cosetTerminalVector
      exact integral_eq_zero_of_ae (ae_of_all _ fun t => hT' t x h)
    exact hx (by simp only [hz,sub_self,zero_pow (by decide : 2 ≠ 0)])
  rw [hfin]
  exact hkin

theorem cosetTransport_log_le {r : ℝ} (hr : 0 < r) (Λ ε : ℕ → ℝ) (hΛ : ∀ j, 0 < Λ j)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (o : X) {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {ρ : ℝ} (hρ : 0 < ρ) (l : ℕ)
    (htotal : ρ+(∑ i ∈ Finset.range (l+1), δ i) < 1/8)
    {s₀ s₁ τ n N e D : ℝ} (hab : s₀ ≤ s₁) (hτ : 0 ≤ τ) (hn : 0 ≤ n) (hN : 0 ≤ N) :
    let C := cosetIntermediateConnection (G := G) hr Λ hΛ h₂ h₄ h₆ o δ hδ hρ htotal
    let Cf := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ htotal
    let V := ∑ i ∈ hb.toFinset, dist (b i • o) (b (i+1) • o)
    (∀ j (hj : j < l) s, cosetLayerPotential o r δ ρ l j v b s -
      cosetLayerPotential o r δ ρ l (j+1) v b s - 4*ε j ≤ -(C ⟨j,hj⟩).theta v b s) →
    e ≤ (∫ s in s₀..s₁, 1/5-cosetLayerPotential o r δ ρ l l v b s) →
    D ≤ (∫ s in s₀..s₁, -Cf.theta v b s) →
    (∫ s in s₀..s₁, (cosetTransportConnection C Cf τ n N).theta v b s) ≤
      τ*(n*((s₁-s₀)*(∑ j : Fin l, 4*ε j)+(2*δ 0/r)*V-e)-N*D) := by
  intro C Cf V hstep hend hdrift
  let q := fun u => cosetScoreMaximum r ((avg (cdf δ l) v b u).mapDomain (· • o))
  let A := fun (j : ℕ) s => if hj : j < l then -(C ⟨j,hj⟩).theta v b s else 0
  let P := fun j s => cosetLayerPotential o r δ ρ l j v b s
  let D₀ := fun s => 1/5-P 0 s
  have hA (j : ℕ) (hj : j < l) : IntervalIntegrable (A j) volume s₀ s₁ := by
    simp only [A,dite_eq_left hj]
    change IntervalIntegrable (-(fun s => (C ⟨j,hj⟩).theta v b s)) volume s₀ s₁
    exact ((C ⟨j,hj⟩).continuous_theta hb v).neg.intervalIntegrable s₀ s₁
  have hE (s : ℝ) (j : ℕ) (hj : j < l) : P j s-P (j+1) s-4*ε j ≤ A j s := by
    simpa only [A,dite_eq_left hj] using hstep j hj s
  have hD := integral_initialLayer_cost hr h₂ o hb v hv hb.toFinset
    (fun i hi => hb.mem_toFinset.mpr hi) δ hδ hρ l hab
  have hqc : Continuous q := by
    simpa only [q,zero_add] using continuous_cosetScoreMaximum hr o h₂ hb v hv (cdf_dist' hδ l) (cdf_smooth hδ l) 0
  have hLoss : terminalScoreLoss ρ q = fun s => 1/5-P l s :=
    funext (terminalScoreLoss_eq_potential o r δ hρ l v b)
  have hPot := (continuous_terminalScoreLoss hρ hqc).intervalIntegrable (μ := volume) s₀ s₁
  rw [hLoss] at hPot
  let B := fun s => -Cf.theta v b s
  have he (s : ℝ) : (cosetTransportConnection C Cf τ n N).theta v b s =
      -τ*(n*(∑ j ∈ Finset.range l, A j s)+N*B s) := by
    rw [theta_cosetTransportConnection C Cf τ n N v hb,← Fin.sum_univ_eq_sum_range]
    simp only [A,Fin.isLt,dite_eq_left,B]
  have he' := funext he
  have h := transport_log_le l A P (fun j _ => 4*ε j) B D₀ hab hn hN hτ hA
    ((Cf.continuous_theta hb v).neg.intervalIntegrable s₀ s₁) hD.1 (fun s _ j hj => hE s j hj)
    (fun s _ => by dsimp only [D₀]; ring)
    (εtotal := ∑ j : Fin l, 4*ε j)
    (fun _ _ => (Fin.sum_univ_eq_sum_range (fun j => 4*ε j) l).symm.le)
    hD.2 hend hPot hdrift
  rw [← he'] at h
  exact h

end Bost.LocallyCompact
