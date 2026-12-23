module

public import Bost.Bounds.Coeff
public import Bost.LocallyCompact.HaarResidualRows
public import Bost.Bounds.Matrix
public import Bost.LocallyCompact.HaarMarkedDiscard
public import Bost.LocallyCompact.HaarDiscardRates

@[expose] public section

noncomputable section
open Filter Set Metric MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp
  Bost.Analytic
open scoped NNReal ENNReal Matrix.Norms.Operator

namespace Bost.Bounds

open Bost.An Bost.An.Cn Bost.An.Ops Bost.An.Kernel Bost.An.Rows Bost.LocallyCompact Bost.LocallyCompact.HaarWords

theorem respectsCosetLabels_transport {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X]
    {r : ℝ} (hr : 0 < r) (Λ : ℕ → ℝ) (hΛ : ∀ j, 0 < Λ j)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {ρ : ℝ}
    (hρ : 0 < ρ) {l : ℕ} (htotal : ρ+(∑ i ∈ Finset.range (l+1), δ i) < 1/8) (τ n N : ℝ) :
    Conn.RespectsCosetLabels (cosetTransportConnection
      (cosetIntermediateConnection (G := G) hr Λ hΛ h₂ h₄ h₆ o δ hδ hρ htotal)
      (cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ htotal) τ n N) o := by
  unfold cosetTransportConnection
  refine Conn.RespectsCosetLabels.weighted _ fun j => ?_
  cases j with
  | none =>
    show Conn.RespectsCosetLabels (cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ htotal) o
    unfold cosetTerminalConnection
    exact sampledLayerConnection_respectsCosetLabels _ _ _ _ _ _ _ _ _ _ _ _
  | some j =>
    show Conn.RespectsCosetLabels
      (cosetIntermediateConnection (G := G) hr Λ hΛ h₂ h₄ h₆ o δ hδ hρ htotal j) o
    unfold cosetIntermediateConnection
    exact sampledLayerConnection_respectsCosetLabels _ _ _ _ _ _ _ _ _ _ _ _

theorem respectsCosetLabels_transportForm {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] {C₀ : ℝ} (hX : GrowthBound X C₀) (o : X)
    {L n ρ εstar : ℝ} (hL : 1 ≤ L) (hn : 0 < n) (l : ℕ) (hl' : dyadicTimeScale L n l ≤ 1/32)
    (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hεstar : 0 < εstar) (τ ν : ℝ) :
    Conn.RespectsCosetLabels (transportForm (G := G) hX o hL hn l hl' hρ hρ' hεstar τ ν) o :=
  respectsCosetLabels_transport _ _ _ _ _ _ o _ _ hρ _ τ n _

theorem logZ_le {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    [MulAction.IsPretransitive G X] {C₀ : ℝ} (hX : GrowthBound X C₀) (o : X)
    {L n ρ εstar τ ν : ℝ} (hL : 1 ≤ L) (hn : 0 < n) {l : ℕ}
    (hl : (1/64:ℝ) ≤ dyadicTimeScale L n l) (hl' : dyadicTimeScale L n l ≤ 1/32)
    (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hρsmall : (64*Cmu 1)*(2*ρ) ≤ 0.01)
    (hεstar : 0 < εstar) (hεstar' : εstar ≤ 1/1000) (hτ : 0 ≤ τ)
    {b : ℤ → G} (hb : Tame b) {v : ℤ → ℝ} (hv : Monotone v) {m : ℤ} (h0 : v 0 = 0)
    (hm : 0 ≤ v m) (h9 : v m ≤ 9) :
    (transportForm (G := G) hX o hL hn l hl' hρ hρ' hεstar τ ν).logZ b 0 m v ≤
      τ*(36*εstar*n+2*(∑ i ∈ hb.toFinset, dist (b i • o) (b (i+1) • o))/L) := by
  have h := (transport hX o hL hn hl hl' hρ hρ' hρsmall hεstar hεstar' hτ hb v hv hm h9 (ν := ν)).2
  simpa only [Conn.logZ, h0] using h

def historyVariation {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] (o : X)
    (x : History G) : ℝ :=
  ∑ i ∈ x.tame.toFinset.filter (· < 0), dist (x.b i • o) (x.b (i+1) • o) + dist (x.b 0 • o) o

theorem kernelLabels_variation_le {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] (o : X) (x : History G) {m : ℕ} (u : Fin (m+1) → HaarLabel G)
    (S : Finset ℤ) :
    ∑ i ∈ S, dist (kernelLabels x u i • o) (kernelLabels x u (i+1) • o) ≤
      historyVariation o x + totalLength (displacement o) (m+1) u := by
  set d : ℤ → ℝ := fun i => dist (kernelLabels x u i • o) (kernelLabels x u (i+1) • o) with hd
  set c : Fin (m+1) → G := Fin.cons (HaarLabel.groupValue (u 0)) (fun i => HaarLabel.groupValue (u i.succ))
    with hc
  have hc' : ∀ j, c j = HaarLabel.groupValue (u j) := fun j => by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [hc]
    · simp [hc]
  have hk : ∀ i : ℤ, kernelLabels x u i = if i ≤ 0 then x.b i else walk c i.toNat := fun i => rfl
  let T := x.tame.toFinset.filter (· < 0) ∪ Finset.Icc 0 (m:ℤ)
  have hsupp : ∀ i, d i ≠ 0 → i ∈ T := by
    intro i hi
    have hne : kernelLabels x u i ≠ kernelLabels x u (i+1) := fun h => hi (by simp [hd, h])
    by_cases hi0 : i < 0
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨x.tame.mem_toFinset.mpr ?_, hi0⟩)
      rw [hk, hk, ite_eq_left hi0.le, ite_eq_left (show i+1 ≤ 0 by omega)] at hne
      exact hne
    · refine Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨not_lt.mp hi0, le_of_not_gt fun e => hne ?_⟩)
      exact extendB_tail e
  have hdn : ∀ i, 0 ≤ d i := fun i => dist_nonneg
  have h1 : ∑ i ∈ S, d i ≤ ∑ i ∈ T, d i := by
    rw [← Finset.sum_filter_ne_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => hsupp i (Finset.mem_filter.mp hi).2)
      (fun i _ _ => hdn i)
  have hdisj : Disjoint (x.tame.toFinset.filter (· < 0)) (Finset.Icc 0 (m:ℤ)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_Icc.mp hi').1
    omega
  have h2 : ∑ i ∈ x.tame.toFinset.filter (· < 0), d i =
      ∑ i ∈ x.tame.toFinset.filter (· < 0), dist (x.b i • o) (x.b (i+1) • o) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi0 := (Finset.mem_filter.mp hi).2
    simp only [hd, hk, ite_eq_left hi0.le, ite_eq_left (show i+1 ≤ 0 by omega)]
  have hIcc : Finset.Icc (0:ℤ) m = (Finset.range (m+1)).map Nat.castEmbedding := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨h0, hm⟩
      exact ⟨i.toNat, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  have hstep : ∀ j : Fin (m+1), dist (walk c j.val • o) (walk c (j.val+1) • o) = displacement o (c j) := by
    intro j
    rw [walk_step, mul_smul, dist_smul, displacement]
  have h3 : ∑ i ∈ Finset.Icc (0:ℤ) m, d i ≤ dist (x.b 0 • o) o + totalLength (displacement o) (m+1) u := by
    rw [hIcc, Finset.sum_map, Finset.sum_range, Fin.sum_univ_succ]
    have htl : totalLength (displacement o) (m+1) u = displacement o (c 0) +
        ∑ j : Fin m, displacement o (c j.succ) := by
      rw [totalLength, Fin.sum_univ_succ]
      simp only [hc']
    rw [htl]
    have hd0 : d ((Nat.castEmbedding : ℕ ↪ ℤ) ((0 : Fin (m+1)) : ℕ)) ≤
        dist (x.b 0 • o) o + displacement o (c 0) := by
      have e0 : kernelLabels x u 0 = x.b 0 := by rw [hk, ite_eq_left le_rfl]
      have e1 : kernelLabels x u 1 = walk c 1 := by rw [hk, ite_eq_right (by norm_num)]; rfl
      have h := hstep 0
      simp only [Fin.val_zero, walk_zero, one_smul, zero_add] at h
      simp only [hd, Fin.val_zero, Nat.castEmbedding_apply, Nat.cast_zero, zero_add, e0, e1]
      rw [← h]
      exact dist_triangle _ _ _
    have hdj : ∀ j : Fin m, d ((Nat.castEmbedding : ℕ ↪ ℤ) ((j.succ : Fin (m+1)) : ℕ)) =
        displacement o (c j.succ) := by
      intro j
      rw [← hstep j.succ]
      simp only [hd, Nat.castEmbedding_apply, Fin.val_succ]
      rw [hk, hk, ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 3
    rw [Finset.sum_congr rfl fun j _ => hdj j]
    linarith
  calc ∑ i ∈ S, d i ≤ ∑ i ∈ T, d i := h1
    _ = ∑ i ∈ x.tame.toFinset.filter (· < 0), d i + ∑ i ∈ Finset.Icc (0:ℤ) m, d i :=
      Finset.sum_union hdisj
    _ ≤ _ := by
      rw [h2, historyVariation]
      linarith

theorem logZ_kernel_le {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    [MulAction.IsPretransitive G X] {C₀ : ℝ} (hX : GrowthBound X C₀) (o : X)
    {L n ρ εstar τ ν κ V : ℝ} (hL : 1 ≤ L) (hn : 0 < n) {l : ℕ}
    (hl : (1/64:ℝ) ≤ dyadicTimeScale L n l) (hl' : dyadicTimeScale L n l ≤ 1/32)
    (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hρsmall : (64*Cmu 1)*(2*ρ) ≤ 0.01)
    (hεstar : 0 < εstar) (hεstar' : εstar ≤ 1/1000) (hτ : τ ∈ Icc (0:ℝ) 1) (hκ : 0 < κ)
    (hκL : 2/L ≤ κ/2) (x : History G) (hV : historyVariation o x ≤ V) {v : ℤ → ℝ} (hv : Monotone v)
    {m : ℕ} (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) (ht : (∑ j, (t j:ℝ)) ≤ 9) :
    (transportForm (G := G) hX o hL hn l hl' hρ hρ' hεstar τ ν).logZ (kernelLabels x u) 0 m
      (kernelTimes v t) ≤ (κ/2)*(V+totalLength (displacement o) (m+1) u)+36*εstar*n := by
  have hb := tame_kernelLabels x u
  have hw := kernelTimes_mono v hv t ht
  have h0 : kernelTimes v t 0 = 0 := by simp [kernelTimes, extendT]
  have hmT : kernelTimes v t m = ∑ j, (t j:ℝ) := by
    have h := kernelTimes_length v t
    simp only [len, zero_add, h0, sub_zero] at h
    exact h
  have hs0 : 0 ≤ ∑ j, (t j:ℝ) := Finset.sum_nonneg fun j _ => NNReal.coe_nonneg _
  have hlog := logZ_le hX o hL hn hl hl' hρ hρ' hρsmall hεstar hεstar' hτ.1 hb hw (m := m) h0
    (hmT ▸ hs0) (hmT ▸ ht) (ν := ν)
  have hVt := kernelLabels_variation_le o x u hb.toFinset
  set Vt := ∑ i ∈ hb.toFinset, dist (kernelLabels x u i • o) (kernelLabels x u (i+1) • o)
  set W := totalLength (displacement o) (m+1) u
  have hVt0 : 0 ≤ Vt := Finset.sum_nonneg fun i _ => dist_nonneg
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hpos : 0 ≤ 36*εstar*n+2*Vt/L := by positivity
  have h1 : τ*(36*εstar*n+2*Vt/L) ≤ 36*εstar*n+2*Vt/L :=
    mul_le_of_le_one_left hpos hτ.2
  have h2 : 2*Vt/L ≤ κ/2*(V+W) := by
    calc 2*Vt/L = 2/L*Vt := by ring
      _ ≤ κ/2*Vt := mul_le_mul_of_nonneg_right hκL hVt0
      _ ≤ _ := mul_le_mul_of_nonneg_left (hVt.trans (by linarith)) (by positivity)
  calc _ ≤ τ*(36*εstar*n+2*Vt/L) := hlog
    _ ≤ 36*εstar*n+2*Vt/L := h1
    _ ≤ 36*εstar*n+κ/2*(V+W) := by linarith
    _ = _ := by ring

theorem fisher_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ ∫ s, (deriv (mo ρ) s)^2/(mo ρ s) :=
  integral_nonneg fun _ => div_nonneg (sq_nonneg _)
    (mul_nonneg (inv_nonneg.2 hρ.le) (ContDiffBump.nonneg_normed _ _))

theorem logZ_discard_le {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    [MulAction.IsPretransitive G X] {C₀ : ℝ} (hX : GrowthBound X C₀) (o : X)
    {L n ρ εstar κ V : ℝ} (hL : 1 ≤ L) (hn : 0 < n) {l : ℕ}
    (hl : (1/64:ℝ) ≤ dyadicTimeScale L n l) (hl' : dyadicTimeScale L n l ≤ 1/32)
    (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hρsmall : (64*Cmu 1)*(2*ρ) ≤ 0.01)
    (hεstar : 0 < εstar) (hεstar' : εstar ≤ 1/1000) (hκ : 0 < κ)
    (hκL : 2/L ≤ κ/2) (x : History G) (hV : historyVariation o x ≤ V) {v : ℤ → ℝ} (hv : Monotone v)
    {m : ℕ} (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) (h2 : 2 ≤ ∑ j, (t j:ℝ))
    (h9 : (∑ j, (t j:ℝ)) ≤ 9)
    (hbig : 0 < ∫ s, (deriv (mo ρ) s)^2/(mo ρ s) →
      ρ/5*n ≤ n^(1+1/8:ℝ)*((1/2*n^(-(1/32):ℝ))^2/(9*∫ s, (deriv (mo ρ) s)^2/(mo ρ s))))
    (hdisc : min (cosetScoreMaximum (L^2) ((avg (cdf (dyadicTimeScale L n) l) (kernelTimes v t)
        (kernelLabels x u) (-1/2)).mapDomain (· • o)))
      (cosetScoreMaximum (L^2) ((avg (cdf (dyadicTimeScale L n) l) (kernelTimes v t)
        (kernelLabels x u) ((∑ j, (t j:ℝ))-1/2)).mapDomain (· • o))) ≤ 0.72 ∨
      (1/2*n^(-(1/32):ℝ))^2 < ∑ᶠ y, (cosetTerminalVector o (L^2) (dyadicTimeScale L n) l ρ
        (kernelTimes v t) (kernelLabels x u) (∑ j, (t j:ℝ)) y -
        cosetTerminalVector o (L^2) (dyadicTimeScale L n) l ρ (kernelTimes v t) (kernelLabels x u) 0 y)^2) :
    (transportForm (G := G) hX o hL hn l hl' hρ hρ' hεstar 1 (1/8)).logZ (kernelLabels x u) 0 m
      (kernelTimes v t) ≤ (κ/2)*(V+totalLength (displacement o) (m+1) u)+(36*εstar-ρ/5)*n := by
  have hb := tame_kernelLabels x u
  have hw := kernelTimes_mono v hv t h9
  have h0 : kernelTimes v t 0 = 0 := by simp [kernelTimes, extendT]
  have hmT : kernelTimes v t m = ∑ j, (t j:ℝ) := by
    have h := kernelTimes_length v t
    simp only [len, zero_add, h0, sub_zero] at h
    exact h
  have ht := transport hX o hL hn hl hl' hρ hρ' hρsmall hεstar hεstar' zero_le_one hb (kernelTimes v t) hw
    (T := ∑ j, (t j:ℝ)) (ν := 1/8) (by linarith) h9
  dsimp only at ht
  have h1 := ht.1 h2
  set J := ∫ s, (deriv (mo ρ) s)^2/(mo ρ s) with hJ
  set Sπ := ∑ᶠ y, (cosetTerminalVector o (L^2) (dyadicTimeScale L n) l ρ (kernelTimes v t)
    (kernelLabels x u) (∑ j, (t j:ℝ)) y -
    cosetTerminalVector o (L^2) (dyadicTimeScale L n) l ρ (kernelTimes v t) (kernelLabels x u) 0 y)^2
    with hSπ
  set qq := min (cosetScoreMaximum (L^2) ((avg (cdf (dyadicTimeScale L n) l) (kernelTimes v t)
        (kernelLabels x u) (-1/2)).mapDomain (· • o)))
      (cosetScoreMaximum (L^2) ((avg (cdf (dyadicTimeScale L n) l) (kernelTimes v t)
        (kernelLabels x u) ((∑ j, (t j:ℝ))-1/2)).mapDomain (· • o))) with hqq
  have hJ0 : 0 ≤ J := fisher_nonneg hρ
  have hS0 : 0 ≤ Sπ := finsum_nonneg fun y => sq_nonneg _
  have hn0 : 0 ≤ n^(1+1/8:ℝ) := Real.rpow_nonneg hn.le _
  have hite : 0 ≤ (if qq ≤ 0.72 then ρ/5 else 0) := by split_ifs <;> linarith
  have hgain : ρ/5*n ≤ n*(if qq ≤ 0.72 then ρ/5 else 0)+n^(1+1/8:ℝ)*(Sπ/(9*J)) := by
    have hA : 0 ≤ n*(if qq ≤ 0.72 then ρ/5 else 0) := mul_nonneg hn.le hite
    have hB : 0 ≤ n^(1+1/8:ℝ)*(Sπ/(9*J)) := mul_nonneg hn0 (div_nonneg hS0 (by positivity))
    rcases hdisc with hq | hπ
    · rw [ite_eq_left hq]
      linarith
    · rcases hJ0.lt_or_eq with hJp | hJz
      · have hsmall : (1/2*n^(-(1/32):ℝ))^2/(9*J) ≤ Sπ/(9*J) :=
          div_le_div_of_nonneg_right hπ.le (by positivity)
        have := (hbig hJp).trans (mul_le_mul_of_nonneg_left hsmall hn0)
        linarith
      · exfalso
        have hL0 : 0 < L := zero_lt_one.trans_le hL
        have hr : (0:ℝ) < L^2 := by positivity
        have hdisp := cosetTerminal_displacement (G := G) hr (hX.ball_finite (R := 2*L^2)
          (by nlinarith [one_le_pow₀ hL (n := 2)])) o hb (kernelTimes v t) (dyadicTimeScale L n)
          (dyadicTimeScale_pos hL0 hn) hρ l (dyadicTimeScale_total hL0 hn l hl' hρ')
          (s₀ := 0) (s₁ := ∑ j, (t j:ℝ)) (by linarith)
        dsimp only at hdisp
        rw [← hJ, ← hJz, zero_mul, zero_mul] at hdisp
        have : 0 < (1/2*n^(-(1/32):ℝ))^2 := by positivity
        linarith
  have hVt := kernelLabels_variation_le o x u hb.toFinset
  set Vt := ∑ i ∈ hb.toFinset, dist (kernelLabels x u i • o) (kernelLabels x u (i+1) • o)
  set W := totalLength (displacement o) (m+1) u
  have hVt0 : 0 ≤ Vt := Finset.sum_nonneg fun i _ => dist_nonneg
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have h2' : 2*Vt/L ≤ κ/2*(V+W) := by
    calc 2*Vt/L = 2/L*Vt := by ring
      _ ≤ κ/2*Vt := mul_le_mul_of_nonneg_right hκL hVt0
      _ ≤ _ := mul_le_mul_of_nonneg_left (hVt.trans (by linarith)) (by positivity)
  have hlog : (transportForm (G := G) hX o hL hn l hl' hρ hρ' hεstar 1 (1/8)).logZ (kernelLabels x u) 0 m
      (kernelTimes v t) = ∫ s in (0:ℝ)..(∑ j, (t j:ℝ)),
        (transportForm (G := G) hX o hL hn l hl' hρ hρ' hεstar 1 (1/8)).theta (kernelTimes v t)
          (kernelLabels x u) s := by
    simp only [Conn.logZ, h0, hmT]
  rw [hlog]
  refine h1.trans ?_
  have : (36*εstar*n+2*Vt/L-n*(if qq ≤ 0.72 then ρ/5 else 0)-n^(1+1/8:ℝ)*(Sπ/(9*J))) ≤
      (κ/2)*(V+W)+(36*εstar-ρ/5)*n := by nlinarith
  linarith

theorem eventually_fisher_gain (ρ J : ℝ) : ∀ᶠ n : ℕ in atTop, 0 < J →
    ρ/5*n ≤ (n:ℝ)^(1+1/8:ℝ)*((1/2*(n:ℝ)^(-(1/32):ℝ))^2/(9*J)) := by
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (36*J*ρ/5), eventually_gt_atTop 0] with n hn hn0 hJ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hp : 36*J*ρ/5 ≤ (n:ℝ)^(1/16:ℝ) := hn
  have e1 : (1/2*(n:ℝ)^(-(1/32):ℝ))^2 = 1/4*(n:ℝ)^(-(1/16):ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(-(1/32):ℝ)) 2, ← Real.rpow_mul hn'.le]
    norm_num
  have e2 : (n:ℝ)^(1+1/8:ℝ)*(n:ℝ)^(-(1/16):ℝ) = n*(n:ℝ)^(1/16:ℝ) := by
    rw [← Real.rpow_add hn', show (1+1/8:ℝ)+(-(1/16)) = 1+1/16 by norm_num, Real.rpow_add hn',
      Real.rpow_one]
  have hk : (n:ℝ)^(1+1/8:ℝ)*((1/2*(n:ℝ)^(-(1/32):ℝ))^2/(9*J)) = n*(n:ℝ)^(1/16:ℝ)/(36*J) := by
    rw [e1, ← e2]
    field_simp
    ring
  rw [hk, le_div_iff₀ (by positivity)]
  have hn1 : 0 ≤ (n:ℝ) := hn'.le
  nlinarith

theorem weighted_pointwise {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] (o : X) (k : ResidualKind) (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (I J : Finset ℤ) {m : ℕ} (hi : ∀ i ∈ I, i < 0) (hJ : J ⊆ Finset.Ioo 0 (m:ℤ))
    {n ζ κ V γ' gain : ℝ} (hn : 1 ≤ n) (hζ : 0 < ζ) (hκ : 0 < κ) (hV : historyVariation o x ≤ V)
    (z : WordLayerDomain G m) (V' : ℝ)
    (hfinal : 1 ≤ ∑ j, (z.2 j:ℝ) → V' ≤ totalLength (displacement o) (m+1) z.1)
    (hq : 2 ≤ ∑ j, (z.2 j:ℝ) → (∑ j, (z.2 j:ℝ)) ≤ 9 →
      C.logZ (kernelLabels x z.1) 0 m (kernelTimes v z.2) ≤
        (κ/2)*(V+totalLength (displacement o) (m+1) z.1)+gain)
    (hcoef : (∑ j, (z.2 j:ℝ)) ≤ 9 → ∀ H : Finset ℤ,
      |residualWordForm k C x v z.1 z.2 H| ≤ (256:ℝ)^(m+1)*Real.exp (γ'*n)*
        haarExteriorWeight n (64*ζ) (fun i => dist (kernelLabels x z.1 i • o)
          (kernelLabels x z.1 (i+1) • o)) H) :
    let D := 1+2/κ
    |((64*ζ)*n)^J.card/((64*ζ)*n)^I.card*Real.exp (κ*(V'-V))*
        residualWordCoefficient k C x v I J z.1 z.2| ≤
      (256*Real.exp (γ'*n)*8*D^3*Real.exp gain)*((256*(16*D*(64*ζ)))*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*
        Real.exp ((2*κ)*totalLength (displacement o) (m+1) z.1) := by
  dsimp only
  have hR0 : 0 ≤ (256*Real.exp (γ'*n)*8*(1+2/κ)^3*Real.exp gain)*
      ((256*(16*(1+2/κ)*(64*ζ)))*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*
      Real.exp ((2*κ)*totalLength (displacement o) (m+1) z.1) := by
    have : 0 ≤ (1+(m:ℝ)/n) := by have : (0:ℝ) ≤ m/n := by positivity
                                 linarith
    positivity
  by_cases hz : 2 ≤ ∑ j, (z.2 j:ℝ) ∧ ∑ j, (z.2 j:ℝ) ≤ 9
  swap
  · have he : residualWordForm k C x v z.1 z.2 = 0 := by
      rcases not_and_or.mp hz with h | h
      · exact residualWordForm_zero_of_length k C x v z.1 z.2 (Or.inl (lt_of_not_ge h))
      · clear hcoef hq
        cases k
        · exact residualWordForm_zero_of_length _ C x v z.1 z.2 (Or.inr (by dsimp only; linarith [lt_of_not_ge h]))
        · exact residualWordForm_zero_of_length _ C x v z.1 z.2 (Or.inr (by dsimp only; linarith [lt_of_not_ge h]))
    rw [show residualWordCoefficient k C x v I J z.1 z.2 = 0 by
      simp [residualWordCoefficient, he, entry], mul_zero, abs_zero]
    exact hR0
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hz
      linarith [hz.1]
    · exact h
  have hTL0 : 0 ≤ totalLength (displacement o) (m+1) z.1 :=
    Finset.sum_nonneg fun i _ => displacement_nonneg o _
  have hpath := (kernelLabels_variation_le o x z.1 (I ∪ future m)).trans
    (show historyVariation o x+totalLength (displacement o) (m+1) z.1 ≤
      V+totalLength (displacement o) (m+1) z.1 by linarith)
  have hcoef' : ∀ H, H ⊆ I ∪ future m →
      |residualWordForm k C x v z.1 z.2 H| ≤
        ((256:ℝ)^(m+1)*Real.exp (γ'*n))*((64*ζ)*n)^H.card*(1+(H.card:ℝ)/n)^((H.card:ℝ)/4)*
          (∏ i ∈ H, (1+dist (kernelLabels x z.1 i • o) (kernelLabels x z.1 (i+1) • o))) := by
    intro H _
    refine (hcoef hz.2 H).trans (le_of_eq ?_)
    unfold haarExteriorWeight
    ring
  have hmain := abs_weightedResidualWordCoefficient_le k C x v z.1 z.2 I J hm hi hJ
    (n := n) (ζ := 64*ζ) (κ := κ) (V := V) (V' := V') (gain := gain)
    (L := totalLength (displacement o) (m+1) z.1) hn (by positivity) hκ (by positivity)
    (a := 2*κ) le_rfl hTL0 (fun i => dist (kernelLabels x z.1 i • o) (kernelLabels x z.1 (i+1) • o))
    (fun i _ => dist_nonneg) hpath (hfinal (by linarith [hz.1])) (hq hz.1 hz.2) hcoef'
  dsimp only at hmain
  calc _ = |residualWordCoefficient k C x v I J z.1 z.2*(((64*ζ)*n)^J.card/((64*ζ)*n)^I.card)*
          Real.exp (κ*(V'-V))| := by
        congr 1
        ring
    _ ≤ _ := hmain
    _ = _ := by
        simp only [mul_pow, pow_succ]
        ring

variable {G X : Type*} {𝕜 A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [T2Space G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [DiscreteTopology X] [Countable X] [DecidableEq X]
  [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ]
  [IsMulLeftInvariant μ] {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem row_bound_parameters {a M γ q : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hγ : 0 < γ) (hq : 0 ≤ q) :
    let κ := a/4
    let D := 1+2/κ
    let K₁ := 4*Real.exp 1*(256*(16*D*64))*9*(M+1)
    let ζ := min (1/(2*K₁)) (γ/(4*K₁))
    let c₀ := 256*(16*D*(64*ζ))
    let dd := 2*(Real.exp 1*(c₀*9*M))
    ∃ εstar > (0 : ℝ), εstar ≤ 1/1000 ∧
    let U : ℕ → ℝ := fun n => 256*Real.exp (γ/4*n)*8*D^3*Real.exp (36*εstar*n)
    ∃ c : ℝ, 0 < ζ ∧ 0 < c ∧
      (∀ᶠ n : ℕ in atTop, q*U n*M*(Real.exp (2*dd*n)+2) ≤ Real.exp (γ*n)) ∧
      (∀ᶠ n : ℕ in atTop, q*U n*M*(2*(1/2:ℝ)^(n^2))+
        (Real.exp ((2*κ-a)*(n:ℝ)^2)*(q*U n*M))*(Real.exp (2*dd*n)+2) ≤ Real.exp (-c*(n:ℝ)^2)) ∧
      2*(2*(Real.exp 1*(c₀*9*M))) ≤ 1/2 ∧ 0 ≤ c₀ ∧ ∀ n, 0 ≤ U n := by
  dsimp only
  set κ := a/4 with hκdef
  have hκ : 0 < κ := by positivity
  set D := 1+2/κ
  set K₁ := 4*Real.exp 1*(256*(16*D*64))*9*(M+1) with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set ζ := min (1/(2*K₁)) (γ/(4*K₁)) with hζdef
  have hζ : 0 < ζ := lt_min (by positivity) (by positivity)
  have hζ₁ : K₁*ζ ≤ 1/2 := by
    have := min_le_left (1/(2*K₁)) (γ/(4*K₁))
    rw [← hζdef] at this
    calc K₁*ζ ≤ K₁*(1/(2*K₁)) := mul_le_mul_of_nonneg_left this hK₁0.le
      _ = 1/2 := by field_simp
  have hζ₂ : K₁*ζ ≤ γ/4 := by
    have := min_le_right (1/(2*K₁)) (γ/(4*K₁))
    rw [← hζdef] at this
    calc K₁*ζ ≤ K₁*(γ/(4*K₁)) := mul_le_mul_of_nonneg_left this hK₁0.le
      _ = γ/4 := by field_simp
  set εstar := min (1/1000) (γ/144) with hεdef
  have hεstar : 0 < εstar := lt_min (by norm_num) (by positivity)
  have hε₁ : εstar ≤ 1/1000 := min_le_left _ _
  have hε₂ : 36*εstar ≤ γ/4 := by
    have := min_le_right (1/1000:ℝ) (γ/144)
    rw [← hεdef] at this
    linarith
  set c₀ := 256*(16*D*(64*ζ)) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set dd := 2*(Real.exp 1*(c₀*9*M)) with hdd
  have hdd0 : 0 ≤ dd := by positivity
  have hcM : 4*(Real.exp 1*(c₀*9*M)) ≤ K₁*ζ := by
    rw [hc₀, hK₁]
    have h1 : M ≤ M+1 := by linarith
    have h2 : 0 ≤ Real.exp 1*(256*(16*D*64))*9*ζ := by positivity
    nlinarith
  have hrate : 2*(2*(Real.exp 1*(c₀*9*M))) ≤ 1/2 := by linarith
  have h2dd : 2*dd ≤ γ/4 := by rw [hdd]; linarith
  set U : ℕ → ℝ := fun n => 256*Real.exp (γ/4*n)*8*D^3*Real.exp (36*εstar*n) with hUdef
  have hU0 : ∀ n, 0 ≤ U n := fun n => by positivity
  have hUM : ∀ᶠ n : ℕ in atTop, q*U n*M*(Real.exp (2*dd*n)+2) ≤ Real.exp (γ*n) := by
    have hlim : Tendsto (fun n : ℕ => Real.exp (γ/4*n)) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity))
    filter_upwards [hlim.eventually_ge_atTop (3*(2048*D^3*(q*M)))] with n hn
    have hx : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have e1 : Real.exp (2*dd*n)+2 ≤ 3*Real.exp (γ/4*n) := by
      have h1 : Real.exp (2*dd*n) ≤ Real.exp (γ/4*n) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2dd hx)
      have h2 : 1 ≤ Real.exp (γ/4*n) := Real.one_le_exp (by positivity)
      linarith
    have e2 : Real.exp (36*εstar*n) ≤ Real.exp (γ/4*n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hε₂ hx)
    have hE : Real.exp (γ*n) = Real.exp (γ/4*n)*Real.exp (γ/4*n)*Real.exp (γ/4*n)*Real.exp (γ/4*n) := by
      simp only [← Real.exp_add]; ring_nf
    calc q*U n*M*(Real.exp (2*dd*n)+2)
        ≤ q*(256*Real.exp (γ/4*n)*8*D^3*Real.exp (γ/4*n))*M*(3*Real.exp (γ/4*n)) := by
          simp only [hUdef]
          gcongr
      _ = (3*(2048*D^3*(q*M)))*Real.exp (γ/4*n)*Real.exp (γ/4*n)*Real.exp (γ/4*n) := by
          ring
      _ ≤ Real.exp (γ/4*n)*Real.exp (γ/4*n)*Real.exp (γ/4*n)*Real.exp (γ/4*n) := by gcongr
      _ = _ := hE.symm
  obtain ⟨c, hc, hdisc⟩ : ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      q*U n*M*(2*(1/2:ℝ)^(n^2)) +
        (Real.exp ((2*κ-a)*(n:ℝ)^2)*(q*U n*M))*(Real.exp (2*dd*n)+2) ≤
      Real.exp (-c*(n:ℝ)^2) := eventually_discardedRowBound (a := a) (b := 2*κ) (by rw [hκdef]; linarith)
    hdd0 (fun n => q*U n*M) (hUM.mono fun n hn => (le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg hq (hU0 n)) hM) (by linarith [Real.exp_pos (2*dd*n)])).trans hn)
  exact ⟨εstar, hεstar, hε₁, c, hζ, hc, hUM, hdisc, hrate, hc₀0, hU0⟩

omit [T2Space G] in
private theorem row_weight_bound (o : X) (k : ResidualKind) (C : Conn G) (x : History G)
    (v : ℤ → ℝ) {d m : ℕ} (initial : Fin (d+1) → X) (old : Fin d → ℝ)
    (hOld : ∀ i, old i ≤ 0) (I : Finset ℤ) (hi : ∀ i ∈ I, i < 0)
    (J : WordMark m) (z : WordLayerDomain G m) {n ζ κ V γ' gain : ℝ} (hn : 1 ≤ n)
    (hζ : 0 < ζ) (hκ : 0 < κ) (hV : historyVariation o x ≤ V)
    (hq : 2 ≤ ∑ j, (z.2 j:ℝ) → (∑ j, (z.2 j:ℝ)) ≤ 9 →
      C.logZ (kernelLabels x z.1) 0 m (kernelTimes v z.2) ≤
        (κ/2)*(V+totalLength (displacement o) (m+1) z.1)+gain)
    (hcoef : (∑ j, (z.2 j:ℝ)) ≤ 9 → ∀ H : Finset ℤ,
      |residualWordForm k C x v z.1 z.2 H| ≤ (256:ℝ)^(m+1)*Real.exp (γ'*n)*
        haarExteriorWeight n (64*ζ) (fun i => dist (kernelLabels x z.1 i • o)
          (kernelLabels x z.1 (i+1) • o)) H) :
    let y := markedNormalizedWindow o initial old v J.val z.1 z.2
    let D := 1+2/κ
    let w := if y.2.card = J.val.card then
      ((64*ζ)*n)^J.val.card/((64*ζ)*n)^I.card*Real.exp (κ*(Timeline.coordinateVariation o y.1-V)) else 0
    |w*residualWordCoefficient k C x v I J.val z.1 z.2| ≤
      (256*Real.exp (γ'*n)*8*D^3*Real.exp gain)*
        ((256*(16*D*(64*ζ)))*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*
        Real.exp ((2*κ)*totalLength (displacement o) (m+1) z.1) := by
  dsimp only
  by_cases hcard : (markedNormalizedWindow o initial old v J.val z.1 z.2).2.card = J.val.card
  · rw [ite_eq_left hcard]
    exact weighted_pointwise o k C x v I J.val hi (Finset.mem_powerset.mp J.2) hn hζ hκ hV z
      (Timeline.coordinateVariation o (markedNormalizedWindow o initial old v J.val z.1 z.2).1)
      (fun hz => (markedNormalizedWindow_retained o initial old v J.val z.1 z.2 hOld hz le_rfl le_rfl).2)
      hq hcoef
  · rw [ite_eq_right hcard, zero_mul, abs_zero]
    positivity

theorem row_bound [MulAction.IsPretransitive G X] {C₀ : ℝ} (hX : GrowthBound X C₀) (o : X)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hρsmall : (64*Cmu 1)*(2*ρ) ≤ 0.01)
    {a M γ : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hγ : 0 < γ) :
    ∃ (εstar : ℝ) (hεstar : 0 < εstar), εstar ≤ 1/1000 ∧ ∃ (ζ c c₀ : ℝ) (U : ℕ → ℝ),
    0 < ζ ∧ 0 < c ∧ 0 ≤ c₀ ∧ (∀ n, 0 ≤ U n) ∧ 2*(2*(Real.exp 1*(c₀*9*M))) ≤ 1/2 ∧
    ∀ᶠ L : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      (Fintype.card ι : ℝ)*U n*M*(Real.exp (2*(2*(Real.exp 1*(c₀*9*M)))*n)+2) ≤ Real.exp (γ*n) ∧
      ∀ (hL : 1 ≤ L) (hn : 0 < (n:ℝ)) (l : ℕ)
      (_ : (1/64:ℝ) ≤ dyadicTimeScale L n l) (hl₁ : dyadicTimeScale L n l ≤ 1/32)
      (τ : ℝ), τ ∈ Icc (0:ℝ) 1 →
      let T := transportForm (G := G) hX o hL hn l hl₁ hρ hρ' hεstar τ (1/8)
      ∀ (p : Matrix ι ι (BanachUnitization 𝕜 (HaarCrossedProduct α μ))),
        Integrable (fun g => Real.exp (a*displacement o g)*‖densityMatrix α p g‖) μ →
        ‖scalarMatrix α p‖+(∫ g, Real.exp (a*displacement o g)*‖densityMatrix α p g‖ ∂μ) ≤ M →
        ∀ (k : ResidualKind) (x : History G) (v : ℤ → ℝ), Monotone v →
        ∀ {d : ℕ} (initial : Fin (d+1) → X) (old : Fin d → ℝ), (∀ i, old i ≤ 0) →
        ∀ (I : Finset ℤ), (∀ i ∈ I, i < 0) → ∀ (V : ℝ), historyVariation o x ≤ V →
        let w := fun (m : ℕ) (J : WordMark m) (z : WordLayerDomain G m) =>
          if (markedNormalizedWindow o initial old v J.val z.1 z.2).2.card = J.val.card then
            ((64*ζ)*n)^J.val.card/((64*ζ)*n)^I.card*
              Real.exp ((a/4)*(Timeline.coordinateVariation o
                (markedNormalizedWindow o initial old v J.val z.1 z.2).1-V)) else 0
        (∀ m (J : WordMark m) (z : WordLayerDomain G m),
          |w m J z*residualWordCoefficient k T x v I J.val z.1 z.2| ≤
            U n*(c₀*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp ((a/2)*totalLength (displacement o) (m+1) z.1)) ∧
        (∃ (K : (m : ℕ) → WordMark m → RowMeasure (MarkedWindow X)
            (Matrix ι ι (BanachUnitization 𝕜 (HaarCrossedProduct α μ))))
          (Q : RowMeasure (MarkedWindow X) (Matrix ι ι (BanachUnitization 𝕜 (HaarCrossedProduct α μ)))),
          (∀ m J, RepresentsMatrixLayer α p m 9
            (fun z => w m J z*residualWordCoefficient k T x v I J.val z.1 z.2)
            (fun z => markedNormalizedWindow o initial old v J.val z.1 z.2) (K m J)) ∧
          (∀ E, Q E = ∑' m, (∑ J, K m J) E) ∧
          Q.variation univ ≤ ENNReal.ofReal (Real.exp (γ*n)) ∧
          Q.variation {y : MarkedWindow X | n^2 < y.1.2.1 ∨ (n:ℝ)^2 < Timeline.coordinateVariation o y.1} ≤
            ENNReal.ofReal (Real.exp (-c*(n:ℝ)^2))) ∧
        (τ = 1 → ∀ (S : (m : ℕ) → WordMark m → Set (WordLayerDomain G m)),
          (∀ m J, MeasurableSet (S m J)) →
          (∀ m J (z : WordLayerDomain G m), z ∈ S m J → 2 ≤ ∑ j, (z.2 j:ℝ) → (∑ j, (z.2 j:ℝ)) ≤ 9 →
            min (cosetScoreMaximum (L^2) ((avg (cdf (dyadicTimeScale L n) l) (kernelTimes v z.2)
                (kernelLabels x z.1) (-1/2)).mapDomain (· • o)))
              (cosetScoreMaximum (L^2) ((avg (cdf (dyadicTimeScale L n) l) (kernelTimes v z.2)
                (kernelLabels x z.1) ((∑ j, (z.2 j:ℝ))-1/2)).mapDomain (· • o))) ≤ 0.72 ∨
            (1/2*(n:ℝ)^(-(1/32):ℝ))^2 < ∑ᶠ y, (cosetTerminalVector o (L^2) (dyadicTimeScale L n) l ρ
              (kernelTimes v z.2) (kernelLabels x z.1) (∑ j, (z.2 j:ℝ)) y -
              cosetTerminalVector o (L^2) (dyadicTimeScale L n) l ρ (kernelTimes v z.2)
                (kernelLabels x z.1) 0 y)^2) →
          ∃ (K : (m : ℕ) → WordMark m → RowMeasure (MarkedWindow X)
              (Matrix ι ι (BanachUnitization 𝕜 (HaarCrossedProduct α μ))))
            (Q : RowMeasure (MarkedWindow X) (Matrix ι ι (BanachUnitization 𝕜 (HaarCrossedProduct α μ)))),
            (∀ m J, RepresentsMatrixLayer α p m 9
              (fun z => (S m J).indicator (w m J) z*residualWordCoefficient k T x v I J.val z.1 z.2)
              (fun z => markedNormalizedWindow o initial old v J.val z.1 z.2) (K m J)) ∧
            (∀ E, Q E = ∑' m, (∑ J, K m J) E) ∧
            Q.variation univ ≤ ENNReal.ofReal (Real.exp (-(ρ/5-γ)*n))) := by
  let κ := a/4
  have hκdef : κ = a/4 := rfl
  have hκ : 0 < κ := by positivity
  have hκa : 2*κ = a/2 := by rw [hκdef]; ring
  let D := 1+2/κ
  let K₁ := 4*Real.exp 1*(256*(16*D*64))*9*(M+1)
  let ζ := min (1/(2*K₁)) (γ/(4*K₁))
  let c₀ := 256*(16*D*(64*ζ))
  let dd := 2*(Real.exp 1*(c₀*9*M))
  have hdd : dd = 2*(Real.exp 1*(c₀*9*M)) := rfl
  obtain ⟨εstar, hεstar, hε₁, c, hζ, hc, hUM, hdisc, hrate, hc₀0, hU0⟩ :=
    row_bound_parameters ha hM hγ (q := (Fintype.card ι:ℝ)) (Nat.cast_nonneg _)
  let U : ℕ → ℝ := fun n => 256*Real.exp (γ/4*n)*8*D^3*Real.exp (36*εstar*n)
  refine ⟨εstar, hεstar, hε₁, ζ, c, c₀, U, hζ, hc, hc₀0, hU0, hrate, ?_⟩
  filter_upwards [coeff (G := G) hX o hρ hρ' hεstar (hε₁.trans (by norm_num)) hζ
    (by positivity : (0:ℝ) < γ/4), eventually_ge_atTop (4/κ)] with L hcoL hLκ
  filter_upwards [hcoL, hdisc, hUM, eventually_ge_atTop 1,
    eventually_fisher_gain ρ (∫ s, (deriv (mo ρ) s)^2/(mo ρ s))] with n hco hdn hbn hn1 hfg
  refine ⟨by simpa only [hdd] using hbn, ?_⟩
  intro hL hn l hl₀ hl₁ τ hτ
  dsimp only
  intro p hp hM' k x v hv d initial old hOld I hi V hV
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hLκ' : 2/L ≤ κ/2 := by
    rw [div_le_iff₀ hL0]
    have := (div_le_iff₀ hκ).mp hLκ
    linarith
  let T := transportForm (G := G) hX o hL hn l hl₁ hρ hρ' hεstar τ (1/8)
  have hC := respectsCosetLabels_transportForm (G := G) hX o hL hn l hl₁ hρ hρ' hεstar τ (1/8)
  let w := fun (m : ℕ) (J : WordMark m) (z : WordLayerDomain G m) =>
    if (markedNormalizedWindow o initial old v J.val z.1 z.2).2.card = J.val.card then
      ((64*ζ)*n)^J.val.card/((64*ζ)*n)^I.card*
        Real.exp ((a/4)*(Timeline.coordinateVariation o (markedNormalizedWindow o initial old v J.val z.1 z.2).1-V)) else 0
  have hw : ∀ m J, Measurable (w m J) := by
    intro m J
    have hread := measurable_markedNormalizedWindow (G := G) (m := m) o initial old v J.val
    have hcard : Measurable (Finset.card : Finset ℕ → ℕ) := measurable_of_countable _
    refine Measurable.ite (measurableSet_eq_fun (hcard.comp hread.snd) measurable_const) ?_ measurable_const
    exact measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
      (((Timeline.measurable_coordinateVariation o).comp hread.fst).sub measurable_const)))
  have hbound (m : ℕ) (J : WordMark m) (z : WordLayerDomain G m) :
      |w m J z*residualWordCoefficient k T x v I J.val z.1 z.2| ≤
        U n*(c₀*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp ((2*κ)*totalLength (displacement o) (m+1) z.1) := by
    have hq : 2 ≤ ∑ j, (z.2 j:ℝ) → (∑ j, (z.2 j:ℝ)) ≤ 9 →
        T.logZ (kernelLabels x z.1) 0 m (kernelTimes v z.2) ≤
          (κ/2)*(V+totalLength (displacement o) (m+1) z.1)+36*εstar*n :=
      fun _ hz => logZ_kernel_le hX o hL hn hl₀ hl₁ hρ hρ' hρsmall hεstar hε₁ hτ hκ hLκ'
        x hV hv z.1 z.2 hz
    exact row_weight_bound o k T x v initial old hOld I hi J z hn1' hζ hκ hV
      (gain := 36*εstar*n) (γ' := γ/4) hq
      (fun hz H => hco hL hn l hl₀ hl₁ τ hτ k x v hv z.1 z.2 hz H)
  have hN : (n:ℝ) ≤ ((n^2:ℕ):ℝ) := by push_cast; nlinarith
  obtain ⟨K', Q, hK, hQ, hQv, hQd⟩ := exists_matrixMarkedRow α p k hC x v initial old hOld I
    (a := a) (b := 2*κ) (M := M) (n := n) (c := c₀) (U := U n) (by rw [hκa]; linarith) hM hn hc₀0
    (hU0 n) hp hM' hrate w hw (fun m J => ae_of_all _ (hbound m J)) (n^2) hN ((n:ℝ)^2)
  refine ⟨?_, ⟨K', Q, hK, hQ, hQv.trans (ENNReal.ofReal_le_ofReal hbn), hQd.trans ?_⟩, ?_⟩
  · intro m J z
    simpa only [hκa] using hbound m J z
  · have hx : 0 ≤ (Fintype.card ι:ℝ)*U n*M*(2*(1/2:ℝ)^(n^2)) := by have := hU0 n; positivity
    have hy : 0 ≤ Real.exp ((2*κ-a)*(n:ℝ)^2)*((Fintype.card ι:ℝ)*U n*M)*(Real.exp (2*dd*n)+2) := by
      have := hU0 n; positivity
    rw [← ENNReal.ofReal_add hx hy]
    exact ENNReal.ofReal_le_ofReal hdn
  intro hτ1 S hSm hS
  subst hτ1
  let wD := fun (m : ℕ) (J : WordMark m) => (S m J).indicator (w m J)
  have hwD : ∀ m J, Measurable (wD m J) := fun m J => (hw m J).indicator (hSm m J)
  let UD := 256*Real.exp (γ/4*n)*8*D^3*Real.exp ((36*εstar-ρ/5)*n)
  have hUD : UD = U n*Real.exp (-(ρ/5)*n) := by
    simp only [UD, U]
    rw [show (36*εstar-ρ/5)*(n:ℝ) = 36*εstar*n+(-(ρ/5)*n) by ring, Real.exp_add]
    ring
  have hUD0 : 0 ≤ UD := by rw [hUD]; have := hU0 n; positivity
  have hboundD : ∀ m (J : WordMark m),
      ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9),
        |wD m J z*residualWordCoefficient k T x v I J.val z.1 z.2| ≤
          UD*(c₀*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp ((2*κ)*totalLength (displacement o) (m+1) z.1) := by
    intro m J
    refine Filter.Eventually.of_forall fun z => ?_
    change |(S m J).indicator (w m J) z * residualWordCoefficient k T x v I J.val z.1 z.2| ≤ _
    by_cases hzS : z ∈ S m J
    · rw [Set.indicator_of_mem hzS]
      have hq (h₂ : 2 ≤ ∑ j, (z.2 j : ℝ)) (h₉ : (∑ j, (z.2 j : ℝ)) ≤ 9) :
          T.logZ (kernelLabels x z.1) 0 m (kernelTimes v z.2) ≤
            (κ / 2) * (V + totalLength (displacement o) (m + 1) z.1) + (36 * εstar - ρ / 5) * n :=
        logZ_discard_le hX o hL hn hl₀ hl₁ hρ hρ' hρsmall hεstar hε₁ hκ hLκ' x hV hv
          z.1 z.2 h₂ h₉ hfg (hS m J z hzS h₂ h₉)
      exact row_weight_bound o k T x v initial old hOld I hi J z hn1' hζ hκ hV
        (gain := (36 * εstar - ρ / 5) * n) (γ' := γ / 4) hq
        (fun hz H => hco hL hn l hl₀ hl₁ 1 hτ k x v hv z.1 z.2 hz H)
    · rw [Set.indicator_of_notMem hzS, zero_mul, abs_zero]
      have hbase : 0 ≤ 1 + (m : ℝ) / n :=
        add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) hn.le)
      exact mul_nonneg (mul_nonneg hUD0 (pow_nonneg
        (mul_nonneg (mul_nonneg hc₀0 hn.le) (Real.rpow_nonneg hbase _)) _)) (Real.exp_nonneg _)
  obtain ⟨KD, QD, hKD, hQD, hQDv, -⟩ := exists_matrixMarkedRow α p k hC x v initial old hOld I
    (a := a) (b := 2*κ) (M := M) (n := n) (c := c₀) (U := UD) (by rw [hκa]; linarith) hM hn hc₀0
    hUD0 hp hM' hrate wD hwD hboundD (n^2) hN ((n:ℝ)^2)
  refine ⟨KD, QD, hKD, hQD, hQDv.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [hUD]
  have hE : Real.exp (-(ρ/5-γ)*n) = Real.exp (γ*n)*Real.exp (-(ρ/5)*n) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hE]
  calc (Fintype.card ι:ℝ)*(U n*Real.exp (-(ρ/5)*n))*M*(Real.exp (2*dd*n)+2)
      = (Fintype.card ι:ℝ)*U n*M*(Real.exp (2*dd*n)+2)*Real.exp (-(ρ/5)*n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbn (Real.exp_nonneg _)

end Bost.Bounds
