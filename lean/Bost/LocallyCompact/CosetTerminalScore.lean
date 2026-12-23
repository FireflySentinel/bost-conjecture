module

public import Bost.LocallyCompact.CosetTerminalEnergy
public import Bost.LocallyCompact.CosetLayerTelescope

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff ProbabilityTheory Classical

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]

theorem cosetScoreMaximum_cv_lipschitz {r : ℝ} (hr : 0 < r)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (o : X)
    {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v)
    {E : ℝ → ℝ} {a d : ℝ} (hE : Dist E a) (hd : 0 < d)
    (s t : ℝ) :
    let P := fun u => (avg (cv d E) v b u).mapDomain (· • o)
    |cosetScoreMaximum r (P t)-cosetScoreMaximum r (P s)| ≤ d⁻¹*Cmu 1*|t-s| := by
  dsimp only
  let P := fun u => (avg (cv d E) v b u).mapDomain (· • o)
  have hmax (u : ℝ) : ∃ x, centreScore r (P u) x = cosetScoreMaximum r (P u) ∧
      ∀ y, centreScore r (P u) y ≤ cosetScoreMaximum r (P u) := by
    obtain ⟨T,hT⟩ := centreScore_finite_support hr (P u).support h₂
    exact (cosetScoreMaximum_on_chart r (P u) (isProb_mapDomain (· • o) (avg_prob hb (hE.cv hd) hv u))
      (insert o T) ⟨o,Finset.mem_insert_self ..⟩ (fun y hy => hT _ Subset.rfl y (fun h => hy (Finset.mem_insert_of_mem h)))).2
  obtain ⟨xs,hxs,hsup⟩ := hmax s
  obtain ⟨xt,hxt,htup⟩ := hmax t
  change |cosetScoreMaximum r (P t)-cosetScoreMaximum r (P s)| ≤ _
  have h (y : X) : |centreScore r (P t) y-centreScore r (P s) y| ≤ d⁻¹*Cmu 1*|t-s| :=
    centreScore_cv_lipschitz o r hb v hv hE hd y s t
  obtain ⟨hlo,_⟩ := abs_le.mp (h xs)
  obtain ⟨_,hhi⟩ := abs_le.mp (h xt)
  exact abs_le.mpr ⟨by linarith [htup xs],by linarith [hsup xt]⟩

def terminalScoreLoss (ρ : ℝ) (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  1/5-∫ t, max 0 (q (s+t)-0.80) ∂timeSample ρ (-1/2)

theorem continuous_terminalScoreLoss {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ} (hq : Continuous q) :
    Continuous (terminalScoreLoss ρ q) := by
  have he (s : ℝ) := translated_timeSample_integral hρ (fun t => max 0 (q t-0.80)) (-1/2) s
  have he' : terminalScoreLoss ρ q = fun s => 1/5-cv ρ (fun t => max 0 (q t-0.80)) (s+(-1/2)) := by
    funext s
    unfold terminalScoreLoss
    rw [he s,moll_integral hρ]
  rw [he']
  exact continuous_const.sub ((cv_smooth hρ
    (continuous_const.max (hq.sub continuous_const)).locallyIntegrable).continuous.comp
      (continuous_id.add continuous_const))

theorem terminalScoreLoss_nonneg {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ} (hqc : Continuous q)
    (hq : ∀ s, q s ≤ 1) (s : ℝ) : 0 ≤ terminalScoreLoss ρ q s := by
  let : Fact (0 < ρ) := ⟨hρ⟩
  let μ := timeSample ρ (-1/2)
  let g := fun t => max 0 (q (s+t)-0.80)
  have hg (t : ℝ) : g t ≤ 1/5 := max_le (by norm_num) (by linarith [hq (s+t)])
  have hi : Integrable g μ := (integrable_const (1/5 : ℝ)).mono'
    (continuous_const.max ((hqc.comp (continuous_const.add continuous_id)).sub continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun t => by simpa only [g,Real.norm_of_nonneg (le_max_left _ _)] using hg t)
  change 0 ≤ 1/5 - ∫ t, g t ∂μ
  refine sub_nonneg.mpr ((integral_mono hi (integrable_const _) hg).trans_eq ?_)
  simp [μ]

theorem terminalScoreLoss_eq_max {ρ K : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ}
    (hK : 0 ≤ K) (hsmall : K*(2*ρ) ≤ 0.01)
    (hLip : ∀ s t, |q t-q s| ≤ K*|t-s|) {s e : ℝ} (he : q (e-1/2) ≤ 0.72)
    (hse : |s-e| ≤ ρ) : terminalScoreLoss ρ q s = 1/5 := by
  rw [terminalScoreLoss,sub_eq_self]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_timeSample_mem_Icc hρ (-1/2)] with t ht
  have ha : |(s+t)-(e-1/2)| ≤ 2*ρ := by
    rw [show s+t-(e-1/2) = (s-e)+(t+1/2) by ring]
    have ht' : |t+1/2| ≤ ρ := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact (abs_add_le _ _).trans (by linarith)
  have h := (le_abs_self (q (s+t)-q (e-1/2))).trans (hLip (e-1/2) (s+t))
  have hq : q (s+t) ≤ 0.80 := by linarith [h.trans ((mul_le_mul_of_nonneg_left ha hK).trans hsmall)]
  exact max_eq_left (sub_nonpos.mpr hq)

theorem integral_terminalScoreLoss {ρ K : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hsmall : K*(2*ρ) ≤ 0.01) {q : ℝ → ℝ} (hqc : Continuous q) (hq : ∀ s, q s ≤ 1)
    (hLip : ∀ s t, |q t-q s| ≤ K*|t-s|) {a b : ℝ} (hab : a+ρ ≤ b) :
    (if min (q (a-1/2)) (q (b-1/2)) ≤ 0.72 then ρ/5 else 0) ≤
      ∫ s in a..b, terminalScoreLoss ρ q s := by
  refine integral_low_endpoint_le (terminalScoreLoss ρ q) (fun s => q (s-1/2)) hρ.le hab
    ((continuous_terminalScoreLoss hρ hqc).continuousOn.integrableOn_compact isCompact_Icc)
    (fun t _ => terminalScoreLoss_nonneg hρ hqc hq t) ?_ ?_
  · intro hl t ht
    exact (terminalScoreLoss_eq_max hρ hK hsmall hLip hl
      (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)).ge
  · intro hr t ht
    exact (terminalScoreLoss_eq_max hρ hK hsmall hLip hr
      (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)).ge

theorem terminalScoreLoss_eq_potential (o : X) (r : ℝ) (δ : ℕ → ℝ) {ρ : ℝ} (_ : 0 < ρ)
    (l : ℕ) (v : ℤ → ℝ) (b : ℤ → G) (s : ℝ) :
    terminalScoreLoss ρ (fun u => cosetScoreMaximum r ((avg (cdf δ l) v b u).mapDomain (· • o))) s =
      1/5-cosetLayerPotential o r δ ρ l l v b s := by
  have he : timeCentreChain (-1/2) [ρ] = timeSample ρ (-1/2) := by
    change (Measure.dirac (-1/2)).bind (timeSampleKernel ρ) = _
    rw [Measure.dirac_bind (ProbabilityTheory.Kernel.measurable _),timeSampleKernel_apply]
  simp only [terminalScoreLoss,cosetLayerPotential,futureScales_last,he]

end Bost.LocallyCompact
