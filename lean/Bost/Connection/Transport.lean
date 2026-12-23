module

public import Bost.Connection.Pairing
public import Bost.LocallyCompact.CosetParallelTransport

@[expose] public section

noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] {C₀ : ℝ}

omit [PseudoMetricSpace X] [IsIsometricSMul G X] in
theorem mapDomain_apply_lin (o : X) (Q : G →₀ ℝ) (x : X) :
    (Q.mapDomain (· • o)) x = lin (fun g : G => if g • o = x then (1:ℝ) else 0) Q := by
  unfold lin
  rw [Finsupp.mapDomain,Finsupp.sum_apply]
  refine Finsupp.sum_congr fun g _ => ?_
  by_cases h : g • o = x <;> simp [h]

theorem pairingLayer_timeSample_gain [MulAction.IsPretransitive G X] (hX : GrowthBound X C₀)
    {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (o : X) {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v)
    {E : ℝ → ℝ} {d a : ℝ} (hd : 0 < d) (hE : Dist E a) (hs : ContDiff ℝ ∞ E) (s w : ℝ) :
    let Y := fun u => (pairingField (G := G) hX hr hε).field ((avg E v b (s+u)).mapDomain (· • o))
    (∫ u, max 0 (cosetScoreMaximum r ((avg E v b (s+u)).mapDomain (· • o))-0.80) ∂timeSample d w) -
      max 0 (cosetScoreMaximum r ((avg (cv d E) v b (s+w)).mapDomain (· • o))-0.80)-4*ε ≤
      ∫ v, ∫ u, (pair (cosetSpatialPair r) (Y u) (Y u)-pair (cosetSpatialPair r) (Y v) (Y u))
        ∂timeSample d w ∂timeSample d w := by
  dsimp only
  have : Fact (0 < d) := ⟨hd⟩
  let ν := timeSample d w
  let P := fun u : ℝ => (avg E v b (s+u)).mapDomain (· • o)
  obtain ⟨L,hL⟩ := exists_letters hb
  let S := L.image (· • o)
  have hp (u : ℝ) : IsProb (P u) := isProb_mapDomain (· • o) (avg_prob hb hE hv _)
  have hS (u : ℝ) : (P u).support ⊆ S :=
    Finsupp.mapDomain_support.trans (Finset.image_subset_image (avg_support hb hL _ _ _))
  have hm (x : X) : Measurable fun u => P u x := by
    simp_rw [P,mapDomain_apply_lin]
    exact ((Sm_lin _).comp_map L (fun u => avg E v b (s+u)) (fun _ => avg_support hb hL _ _ _)
      (avg_smooth hb hs (w := fun _ : ℝ => v) (fun _ => contDiff_const)
        (contDiff_const.add contDiff_id))).continuous.measurable
  obtain ⟨C,hC⟩ := (pairing (G := G) hX).2
  have h2 := ((hC hr).2.2.2.1 hε hε₁).2.2.2.2.1 ν S P hp hS hm
  have hgap := pairingField_gap (G := G) ν S P hX hr hε hS hm
  have hbar : scoreExcess r (∑ x ∈ S, Finsupp.single x (∫ u, P u x ∂ν)) =
      max 0 (cosetScoreMaximum r ((avg (cv d E) v b (s+w)).mapDomain (· • o))-0.80) := by
    have he : centreScore r (∑ x ∈ S, Finsupp.single x (∫ u, P u x ∂ν)) =
        centreScore r ((avg (cv d E) v b (s+w)).mapDomain (· • o)) := by
      funext y
      rw [centreScore_average ν S P hp hS hm r y]
      exact centreScore_timeSample o r hb v hd hE s w y
    unfold scoreExcess cosetScoreMaximum
    rw [he]
  dsimp only at hgap h2
  change (∫ u, scoreExcess r (P u) ∂ν)-max 0 (cosetScoreMaximum r ((avg (cv d E) v b (s+w)).mapDomain (· • o))-0.80)-4*ε ≤
    ∫ v, ∫ u, (pair (cosetSpatialPair r) ((pairingField (G := G) hX hr hε).field (P u))
      ((pairingField (G := G) hX hr hε).field (P u)) - pair (cosetSpatialPair r)
        ((pairingField (G := G) hX hr hε).field (P v)) ((pairingField (G := G) hX hr hε).field (P u))) ∂ν ∂ν
  rw [hgap,← hbar]
  exact h2

theorem pairingLayer_theta_gain [MulAction.IsPretransitive G X] (hX : GrowthBound X C₀)
    {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (o : X) {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v)
    {E : ℝ → ℝ} {d a : ℝ} (hd : 0 < d) (hE : Dist E a) (hs : ContDiff ℝ ∞ E)
    (ha : a < 1/8) (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e) (hsize : ds.sum+d ≤ 1/4) (s : ℝ) :
    let A := (pairingField (G := G) hX hr hε).pullback o
    let C := sampledLayerConnection A (cosetSpatialPair r) (cosetSpatialPair_smul r) hd ds hds hsize E hs hE ha
    let σ := timeCentreChain (-1/2) ds
    let φ := fun (D : ℝ → ℝ) u => max 0 (cosetScoreMaximum r ((avg D v b (s+u)).mapDomain (· • o))-0.80)
    (∫ w, ∫ u, φ E u ∂timeSample d w ∂σ) - (∫ w, φ (cv d E) w ∂σ)-4*ε ≤ -C.theta v b s := by
  dsimp only
  have hr₀ : 0 < r := by linarith
  have h₂ : ∀ z : X, (ball z (2*r)).Finite := hX.ball_finite (by linarith)
  let F := (pairingField (G := G) hX hr hε).pullback o
  let K : F.Lab → F.Lab → ℝ := cosetSpatialPair r
  let C := sampledLayerConnection F K (cosetSpatialPair_smul r) hd ds hds hsize E hs hE ha
  let σ := timeCentreChain (-1/2) ds
  have : IsProbabilityMeasure σ := timeCentreChain_probability (-1/2) ds hds
  have : Fact (0 < d) := ⟨hd⟩
  let Y := fun u => F.Y (avg E v b (s+u))
  let φ := fun (D : ℝ → ℝ) (u : ℝ) => max 0 (cosetScoreMaximum r ((avg D v b (s+u)).mapDomain (· • o))-0.80)
  let H := fun (z : ℝ × ℝ) => pair K (Y z.1) (Y z.2)
  let J := fun (p : ℝ × ℝ) => H (p.2,p.2)-H p
  let W := fun w => ∫ v, ∫ u, J (v,u) ∂timeSample d w ∂timeSample d w
  have hθ := sampledLayerConnection_theta F K (cosetSpatialPair_smul r) hd ds hds hsize E hs hE ha v hb s
  change C.theta v b s = -(∫ w, W w ∂σ) at hθ
  have hJ : Continuous J := by
    have hH : Continuous H := (Var.bil_smooth F K hb hs [] [] (w := fun _ => v) (s := fun _ => s)
      (fun _ => contDiff_const) contDiff_const contDiff_id).continuous
    exact (hH.comp (continuous_snd.prodMk continuous_snd)).sub hH
  obtain ⟨L,hL⟩ := Y_labels F hb
  have hY (u : ℝ) (j : F.Lab) : ‖Y u j‖ ≤ 1 :=
    pairingField_abs_le_one (G := G) hX hr hε _ j
  have hH (p : ℝ × ℝ) : ‖H p‖ ≤ (L.card:ℝ)^2 := by
    rw [Real.norm_eq_abs]
    have h₁ (u : ℝ) : (∑ i ∈ L, |Y u i|) ≤ (L.card:ℝ) := by
      simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Real.norm_eq_abs] using
        Finset.sum_le_sum (s := L) (g := fun _ => (1:ℝ)) (fun i _ => hY u i)
    have h := pair_abs_fin (X := Y p.1) (Y := Y p.2) (T := L) (cosetSpatialPair_abs_le r)
      (fun o ho => (hL o ho E v (s+p.1) 0).1) (fun o ho => (hL o ho E v (s+p.2) 0).1)
    exact h.trans (by rw [pow_two]; exact mul_le_mul (h₁ p.1) (h₁ p.2) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have hJbound (p : ℝ × ℝ) : ‖J p‖ ≤ 2*(L.card:ℝ)^2 :=
    (norm_sub_le _ _).trans ((add_le_add (hH (p.2,p.2)) (hH p)).trans_eq (by ring))
  have hProb (σ : Measure ℝ) [IsProbabilityMeasure σ] : σ.real univ = 1 := by
    rw [Measure.real,measure_univ,ENNReal.toReal_one]
  have hW : Integrable W σ := by
    refine (integrable_const (2*(L.card:ℝ)^2)).mono'
      (stronglyMeasurable_timeSample_pair hd J hJ.measurable).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    have h₁ (v : ℝ) : ‖∫ u, J (v,u) ∂timeSample d w‖ ≤ 2*(L.card:ℝ)^2 := by
      simpa only [hProb,mul_one] using norm_integral_le_of_norm_le_const (μ := timeSample d w) (ae_of_all _ fun u => hJbound (v,u))
    simpa only [W,hProb,mul_one] using norm_integral_le_of_norm_le_const (μ := timeSample d w) (ae_of_all _ h₁)
  have hφ {D : ℝ → ℝ} {d₀ : ℝ} (hD : Dist D d₀) (u : ℝ) : ‖φ D u‖ ≤ 1 := by
    have hh := cosetScoreMaximum_mem_Icc hr₀ o h₂ _
      (isProb_mapDomain (· • o) (avg_prob hb hD hv (s+u)))
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [hh.2])
  have hφc {D : ℝ → ℝ} {d₀ : ℝ} (hD : Dist D d₀) (hD' : ContDiff ℝ ∞ D) : Continuous (φ D) :=
    continuous_const.max ((continuous_cosetScoreMaximum hr₀ o h₂ hb v hv hD hD' s).sub continuous_const)
  have hA : Integrable (fun w => ∫ u, φ E u ∂timeSample d w) σ := by
    refine (integrable_const (1:ℝ)).mono' (stronglyMeasurable_timeSample_integral hd id measurable_id
      (fun p : ℝ × ℝ => φ E p.2) ((hφc hE hs).measurable.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    simpa only [hProb,mul_one] using norm_integral_le_of_norm_le_const (μ := timeSample d w) (ae_of_all _ (hφ hE))
  have hB : Integrable (φ (cv d E)) σ := (integrable_const (1:ℝ)).mono'
    (hφc (hE.cv hd) (cv_smooth hd hE.locInt)).aestronglyMeasurable (ae_of_all _ (hφ (hE.cv hd)))
  have hopen (w : ℝ) : (∫ u, φ E u ∂timeSample d w)-φ (cv d E) w-4*ε ≤ W w :=
    pairingLayer_timeSample_gain hX hr hε hε₁ o hb v hv hd hE hs s w
  have h := integral_mono ((hA.sub hB).sub (integrable_const (4*ε))) hW hopen
  have he := integral_sub (hA.sub hB) (integrable_const (μ := σ) (4*ε))
  simp only [Pi.sub_apply] at h he
  rw [he,integral_sub hA hB,integral_const,hProb,one_smul] at h
  change (∫ w, ∫ u, φ E u ∂timeSample d w ∂σ) - (∫ w, φ (cv d E) w ∂σ)-4*ε ≤ -C.theta v b s
  rw [hθ,neg_neg]
  exact h

def pairingConnection (hX : GrowthBound X C₀) {r : ℝ} (hr : 1 ≤ r) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
    (o : X) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {ρ : ℝ} (hρ : 0 < ρ) {l : ℕ}
    (htotal : ρ+(∑ i ∈ Finset.range (l+1), δ i) < 1/8) : Fin l → Conn G :=
  cosetIntermediateConnection (G := G) (zero_lt_one.trans_le hr) (fun j => pairingRate C₀ r (ε j))
    (fun j => pairingRate_pos C₀ (zero_lt_one.trans_le hr) (hε j)) (hX.ball_finite (R := 2*r) (by linarith))
    (hX.ball_finite (R := 4*r) (by linarith)) (hX.ball_finite (R := 6*r) (by linarith)) o δ hδ hρ htotal

theorem pairingLayerPotential_step [MulAction.IsPretransitive G X] (hX : GrowthBound X C₀) {r : ℝ}
    (hr : 1 ≤ r) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε₁ : ∀ j, ε j ≤ 1/1000)
    (o : X) {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {ρ : ℝ} (hρ : 0 < ρ) {l : ℕ}
    (htotal : ρ+(∑ i ∈ Finset.range (l+1), δ i) < 1/8) (j : ℕ) (hj : j < l) (s : ℝ) :
    cosetLayerPotential o r δ ρ l j v b s - cosetLayerPotential o r δ ρ l (j+1) v b s - 4*ε j ≤
      -(pairingConnection (G := G) hX hr ε hε o δ hδ hρ htotal ⟨j,hj⟩).theta v b s := by
  let ds := futureScales δ ρ l (j+1)
  let φ := fun u : ℝ => max 0 (cosetScoreMaximum r ((avg (cdf δ j) v b (s+u)).mapDomain (· • o))-0.80)
  have hr₀ : 0 < r := by linarith
  have h₂ : ∀ z : X, (ball z (2*r)).Finite := hX.ball_finite (by linarith)
  have hi : Integrable φ (timeCentreChain (-1/2) (δ (j+1)::ds)) := by
    have := timeCentreChain_probability (-1/2) (δ (j+1)::ds)
      (fun e he => by
        rcases List.mem_cons.mp he with rfl|hh
        · exact hδ _
        · exact futureScales_pos δ ρ l (j+1) hδ hρ e hh)
    have hc : Continuous φ := continuous_const.max
      ((continuous_cosetScoreMaximum hr₀ o h₂ hb v hv (cdf_dist' hδ j) (cdf_smooth hδ j) s).sub continuous_const)
    refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    have h := cosetScoreMaximum_mem_Icc hr₀ o h₂ _
      (isProb_mapDomain (· • o) (avg_prob hb (cdf_dist' hδ j) hv (s+u)))
    change ‖max 0 (cosetScoreMaximum r ((avg (cdf δ j) v b (s+u)).mapDomain (· • o))-0.80)‖ ≤ 1
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [h.2])
  have hg := pairingLayer_theta_gain hX hr (hε j) (hε₁ j) o hb v hv (hδ (j+1)) (cdf_dist' hδ j)
    (cdf_smooth hδ j) (cdf_window hj.le hδ hρ htotal) ds (futureScales_pos δ ρ l (j+1) hδ hρ)
    (futureScales_window hj hδ htotal) s
  rw [cosetLayerPotential,cosetLayerPotential,futureScales_step δ ρ hj,cdf_succ]
  change (∫ u, φ u ∂timeCentreChain (-1/2) (δ (j+1)::ds)) - _ - _ ≤ _
  rw [← integral_timeCentreChain_cons (-1/2) (hδ (j+1)) ds
    (futureScales_pos δ ρ l (j+1) hδ hρ) φ hi]
  exact hg

private theorem sum_inv_sq_le (l : ℕ) : (∑ j ∈ Finset.range l, 1/((j:ℝ)+2)^2) ≤ 1-1/((l:ℝ)+1) := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [Finset.sum_range_succ]
    have hl : (0:ℝ) ≤ l := Nat.cast_nonneg l
    have hstep : 1/((l:ℝ)+2)^2 ≤ 1/((l:ℝ)+1)-1/((l:ℝ)+2) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have e : (((l+1 : ℕ) : ℝ))+1 = (l:ℝ)+2 := by push_cast; ring
    rw [e]
    linarith

def transportForm (hX : GrowthBound X C₀) (o : X) {L n ρ εstar : ℝ} (hL : 1 ≤ L) (hn : 0 < n)
    (l : ℕ) (hl' : dyadicTimeScale L n l ≤ 1/32) (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hεstar : 0 < εstar)
    (τ ν : ℝ) : Conn G :=
  cosetTransportConnection
    (pairingConnection (G := G) hX (one_le_pow₀ hL : 1 ≤ L^2) (fun j => εstar/((j:ℝ)+2)^2)
      (fun j => div_pos hεstar (by positivity)) o (dyadicTimeScale L n)
      (dyadicTimeScale_pos (zero_lt_one.trans_le hL) hn) hρ
      (dyadicTimeScale_total (zero_lt_one.trans_le hL) hn l hl' hρ'))
    (cosetTerminalConnection (G := G) (zero_lt_one.trans_le (one_le_pow₀ hL : 1 ≤ L^2))
      (hX.ball_finite (R := 2*L^2) (by nlinarith [one_le_pow₀ hL (n := 2)])) o (dyadicTimeScale L n)
      (dyadicTimeScale_pos (zero_lt_one.trans_le hL) hn) hρ
      (dyadicTimeScale_total (zero_lt_one.trans_le hL) hn l hl' hρ'))
    τ n (n^(1+ν))

theorem transport [MulAction.IsPretransitive G X] (hX : GrowthBound X C₀) (o : X)
    {L n ρ εstar τ ν T : ℝ} (hL : 1 ≤ L) (hn : 0 < n) {l : ℕ}
    (hl : (1/64:ℝ) ≤ dyadicTimeScale L n l) (hl' : dyadicTimeScale L n l ≤ 1/32)
    (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hρsmall : (64*Cmu 1)*(2*ρ) ≤ 0.01)
    (hεstar : 0 < εstar) (hεstar' : εstar ≤ 1/1000) (hτ : 0 ≤ τ)
    {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v) (hT : 0 ≤ T) (hT' : T ≤ 9) :
    let r := L^2
    let δ := dyadicTimeScale L n
    let Θ := (transportForm (G := G) hX o hL hn l hl' hρ hρ' hεstar τ ν).theta v b
    let q := fun u => cosetScoreMaximum r ((avg (cdf δ l) v b u).mapDomain (· • o))
    let π := cosetTerminalVector o r δ l ρ v b
    let J := ∫ t, (deriv (mo ρ) t)^2/(mo ρ t)
    let V := ∑ i ∈ hb.toFinset, dist (b i • o) (b (i+1) • o)
    (2 ≤ T → (∫ s in 0..T, Θ s) ≤ τ*(36*εstar*n+2*V/L -
        n*(if min (q (-1/2)) (q (T-1/2)) ≤ 0.72 then ρ/5 else 0) -
        n^(1+ν)*((∑ᶠ x, (π T x-π 0 x)^2)/(9*J)))) ∧
      (∫ s in 0..T, Θ s) ≤ τ*(36*εstar*n+2*V/L) := by
  intro r δ Θ q π J V
  have hr : 1 ≤ r := one_le_pow₀ hL
  have hδ := dyadicTimeScale_pos (zero_lt_one.trans_le hL) hn
  have htotal := dyadicTimeScale_total (zero_lt_one.trans_le hL) hn l hl' hρ'
  let ε : ℕ → ℝ := fun j => εstar/((j:ℝ)+2)^2
  have hε : ∀ j, 0 < ε j := fun j => div_pos hεstar (by positivity)
  let Cf := cosetTerminalConnection (G := G) (zero_lt_one.trans_le hr)
    (hX.ball_finite (R := 2*r) (by linarith)) o δ hδ hρ htotal
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have h₂ : ∀ z : X, (ball z (2*r)).Finite := hX.ball_finite (by linarith)
  have hε₁ (j : ℕ) : ε j ≤ 1/1000 := by
    have h4 : (1:ℝ) ≤ ((j:ℝ)+2)^2 := by nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    exact (div_le_self hεstar.le h4).trans hεstar'
  have hN : 0 ≤ n^(1+ν) := Real.rpow_nonneg hn.le _
  have hstep := pairingLayerPotential_step (G := G) hX hr ε hε hε₁ o hb v hv δ hδ hρ htotal
  have hcore (e D : ℝ) (he : e ≤ ∫ s in (0:ℝ)..T, 1/5-cosetLayerPotential o r δ ρ l l v b s)
      (hD : D ≤ ∫ s in (0:ℝ)..T, -Cf.theta v b s) :
      (∫ s in 0..T, Θ s) ≤ τ*(36*εstar*n+2*V/L-n*e-n^(1+ν)*D) := by
    have h := cosetTransport_log_le hr₀ (fun j => pairingRate C₀ r (ε j)) ε
      (fun j => pairingRate_pos C₀ hr₀ (hε j)) h₂ (hX.ball_finite (R := 4*r) (by linarith))
      (hX.ball_finite (R := 6*r) (by linarith)) o hb v hv δ hδ hρ l htotal hT hτ hn.le hN
      (fun j hj s => hstep j hj s) he hD
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hτ)
    set S := ∑ j : Fin l, 4*ε j with hS
    have hsum : S ≤ 4*εstar := by
      rw [hS,Fin.sum_univ_eq_sum_range (fun j => 4*ε j) l,← Finset.mul_sum]
      have hs : (∑ j ∈ Finset.range l, ε j) = εstar*∑ j ∈ Finset.range l, 1/((j:ℝ)+2)^2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [ε]; ring
      rw [hs]
      have h1 := sum_inv_sq_le l
      have h2 : 0 ≤ 1/((l:ℝ)+1) := by positivity
      nlinarith
    have hsum0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by linarith [hε j]
    have hL0 : L ≠ 0 := hL₀.ne'
    have hn0 : n ≠ 0 := hn.ne'
    have hδ0 : 2*δ 0/r*V = 2*V/L/n := by
      change 2*(2^0*(L/n))/L^2*V = 2*V/L/n
      rw [pow_zero,one_mul]
      field_simp
    have hT9 : (T-0)*S ≤ 36*εstar := by
      rw [sub_zero]
      nlinarith
    have hn' : n*(2*V/L/n) = 2*V/L := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ hn0
    have h9 := mul_le_mul_of_nonneg_left hT9 hn.le
    have e1 : n*((T-0)*S+2*δ 0/r*V-e)-n^(1+ν)*D = n*((T-0)*S)+n*(2*V/L/n)-n*e-n^(1+ν)*D := by
      rw [hδ0]
      ring
    rw [e1,hn']
    linarith
  have hJ : 0 < J := mollifierFisher_pos hρ
  have hdisp := cosetTerminal_displacement (G := G) hr₀ h₂ o hb v δ hδ hρ l htotal hT
  change (∑ᶠ x, (π T x-π 0 x)^2) ≤ J*(T-0)*(∫ s in (0:ℝ)..T, -Cf.theta v b s) at hdisp
  have hBn : 0 ≤ ∫ s in (0:ℝ)..T, -Cf.theta v b s := by
    rcases hT.eq_or_lt with h0|h0
    · rw [← h0,intervalIntegral.integral_same]
    · by_contra! h
      have hz := mul_neg_of_pos_of_neg (show 0 < J*(T-0) from mul_pos hJ (by linarith)) h
      exact (not_lt_of_ge (finsum_nonneg fun x => sq_nonneg (π T x-π 0 x))) (hdisp.trans_lt hz)
  refine ⟨fun h2T => ?_,?_⟩
  · have hend : (if min (q (-1/2)) (q (T-1/2)) ≤ 0.72 then ρ/5 else 0) ≤
        ∫ s in (0:ℝ)..T, 1/5-cosetLayerPotential o r δ ρ l l v b s := by
      rw [show (-1/2:ℝ) = 0-1/2 by norm_num]
      exact cosetTransport_endpoint hr₀ h₂ o hb v hv δ hδ hρ hl hρsmall (show 0+ρ ≤ T by linarith)
    have hdrift : (∑ᶠ x, (π T x-π 0 x)^2)/(9*J) ≤ ∫ s in (0:ℝ)..T, -Cf.theta v b s := by
      apply (div_le_iff₀ (by positivity)).mpr
      refine hdisp.trans ?_
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show T-0 ≤ 9 by linarith) hJ.le) hBn
      linarith
    exact hcore _ _ hend hdrift
  · have h := hcore 0 0 (cosetTransport_endpoint_nonneg hr₀ h₂ o hb v hv δ hδ hρ l hT) hBn
    simpa only [mul_zero,sub_zero] using h

end Bost.LocallyCompact
