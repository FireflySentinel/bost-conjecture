module

public import Bost.LocallyCompact.CosetTerminalScore
public import Bost.An.Conn.Step

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]

def cosetJumpVariation (o : X) (b : ℤ → G) (v : ℤ → ℝ) (T : Finset ℤ) (d s : ℝ) : ℝ :=
  jumpVariation (fun i : T => b i.1 • o) (fun i : T => b (i.1+1) • o) (fun i : T => v i.1) d s

theorem integral_cosetJumpVariation (o : X) (b : ℤ → G) (v : ℤ → ℝ) (T : Finset ℤ)
    {d : ℝ} (hd : 0 ≤ d) :
    Integrable (cosetJumpVariation o b v T d) ∧
      (∫ s, cosetJumpVariation o b v T d s) = 2*d * ∑ i ∈ T, dist (b i • o) (b (i+1) • o) := by
  rw [show cosetJumpVariation o b v T d = jumpVariation (fun i : T => b i.1 • o)
    (fun i : T => b (i.1+1) • o) (fun i : T => v i.1) d from rfl]
  simpa only [Finset.sum_coe_sort (f := fun i : ℤ => dist (b i • o) (b (i+1) • o))]
    using integral_jumpVariation (fun i : T => b i.1 • o) (fun i : T => b (i.1+1) • o)
      (fun i : T => v i.1) hd

private theorem abs_heav_sub_cv_le_indicator {d : ℝ} (hd : 0 < d) (s v : ℝ) :
    |heav (s-v)-cv d heav (s-v)| ≤ (Icc (v-d) (v+d)).indicator (fun _ => (1:ℝ)) s := by
  have hc : Dist (cv d heav) d := by simpa only [zero_add] using heav_dist.cv hd
  by_cases h : s ∈ Icc (v-d) (v+d)
  · rw [indicator_of_mem h]
    exact abs_le.mpr ⟨by linarith [heav_dist.nonneg (s-v),hc.le_one (s-v)],
      by linarith [heav_dist.le_one (s-v),hc.nonneg (s-v)]⟩
  · rw [indicator_of_notMem h]
    rcases not_and_or.mp h with hl | hr
    · rw [hc.zero _ (by linarith [lt_of_not_ge hl]),heav_dist.zero _ (by linarith [lt_of_not_ge hl])]
      simp
    · rw [hc.one _ (by linarith [lt_of_not_ge hr]),heav_dist.one _ (by linarith [lt_of_not_ge hr])]
      simp

theorem one_sub_initialScore_le_variation {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (o : X) {b : ℤ → G}
    (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v) (T : Finset ℤ)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (s : ℝ) :
    let P := (avg (cv d heav) v b s).mapDomain (· • o)
    1-cosetScoreMaximum r P ≤ cosetJumpVariation o b v T d s/r := by
  dsimp only
  let P := (avg (cv d heav) v b s).mapDomain (· • o)
  obtain ⟨g,hg⟩ := step_letter hb hv s 0
  let φ := fun g' : G => centreWindow r (g' • o) (g • o)
  have h0 : ev φ (avg heav v b s) = 1 := by
    simpa [stepP,φ,centreWindow,ne_of_gt hr] using hg φ
  obtain ⟨S,hS⟩ := centreScore_finite_support hr P.support h₂
  have hmax := (cosetScoreMaximum_on_chart r P
    (isProb_mapDomain (· • o) (avg_prob hb (heav_dist.cv hd) hv s))
    (insert o S) ⟨o,Finset.mem_insert_self ..⟩
    (fun y hy => hS _ Subset.rfl y (fun h => hy (Finset.mem_insert_of_mem h)))).2
  obtain ⟨_,_,hmax⟩ := hmax
  have hh : 1-cosetScoreMaximum r P ≤ |ev φ (avg heav v b s)-ev φ (avg (cv d heav) v b s)| := by
    rw [h0,← centreScore_mapDomain o r _ (g • o)]
    exact (sub_le_sub_left (hmax _) _).trans (le_abs_self _)
  refine hh.trans ?_
  have hsum (E : ℝ → ℝ) : ev φ (avg E v b s) = φ (bL b) -
      ∑ i ∈ T, E (s-v i)*(φ (b i)-φ (b (i+1))) := by
    rw [ev_avg hb,finsum_eq_sum_of_support_subset _ (s := T)]
    intro i hi
    exact hT i (fun h => hi (by simp [h]))
  rw [hsum,hsum,sub_sub_sub_cancel_left,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [cosetJumpVariation,jumpVariation,Finset.sum_coe_sort (f := fun i : ℤ =>
    (Icc (v i-d) (v i+d)).indicator (fun _ => dist (b i • o) (b (i+1) • o)) s),Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sub_mul,abs_mul]
  have hφ := (centreScore_jump_deriv hr P (b i • o) (b (i+1) • o) (g • o)).2
  have he := mul_le_mul (abs_heav_sub_cv_le_indicator hd s (v i))
    (show |φ (b i)-φ (b (i+1))| ≤ dist (b i • o) (b (i+1) • o)/r from hφ)
    (abs_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [abs_sub_comm] at he
  refine he.trans_eq ?_
  by_cases hi : s ∈ Icc (v i-d) (v i+d) <;> simp [hi]

theorem integral_timeAverage_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Continuous f) (hfI : Integrable f) (hn : ∀ s, 0 ≤ f s)
    {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun s => ∫ u, f (s+u) ∂μ) volume a b ∧
      (∫ s in a..b, ∫ u, f (s+u) ∂μ) ≤ ∫ s, f s := by
  let F := fun z : ℝ × ℝ => f (z.2+z.1)
  have hF : Continuous F := hf.comp (continuous_snd.add continuous_fst)
  have he (u : ℝ) : (∫ s, ‖F (s,u)‖) = ∫ s, f s := by
    simp_rw [F,Real.norm_of_nonneg (hn _)]
    exact integral_add_left_eq_self f u
  have hFi : Integrable F (volume.prod μ) := (integrable_prod_iff' hF.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun u => hfI.comp_add_left u, by simp_rw [he]; exact integrable_const _⟩
  have hInt : Integrable (fun s => ∫ u, f (s+u) ∂μ) := by
    simpa only [F,add_comm] using hFi.integral_prod_left
  refine ⟨hInt.intervalIntegrable,?_⟩
  rw [intervalIntegral.integral_of_le hab]
  have hswap := integral_integral_swap (f := fun (s u : ℝ) => f (u+s)) hFi
  change (∫ s, ∫ u, f (u+s) ∂μ) = ∫ u, ∫ s, f (u+s) ∂volume ∂μ at hswap
  simp_rw [integral_add_left_eq_self f] at hswap
  rw [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hswap
  have hle := setIntegral_le_integral hInt
    (ae_of_all _ fun s => integral_nonneg fun u => hn (s+u)) (s := Ioc a b)
  simpa only [add_comm] using hle.trans_eq (by simpa only [add_comm] using hswap)

theorem integral_initialLayer_cost [IsIsometricSMul G X] {r : ℝ} (hr : 0 < r)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (o : X) {b : ℤ → G}
    (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v) (T : Finset ℤ)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {ρ : ℝ} (hρ : 0 < ρ) (l : ℕ) {a b' : ℝ} (hab : a ≤ b') :
    let D := fun s => 1/5-cosetLayerPotential o r δ ρ l 0 v b s
    IntervalIntegrable D volume a b' ∧
      (∫ s in a..b', D s) ≤ (2*δ 0/r) * ∑ i ∈ T, dist (b i • o) (b (i+1) • o) := by
  dsimp only
  let d := δ 0
  let q := fun s => cosetScoreMaximum r ((avg (cv d heav) v b s).mapDomain (· • o))
  let f := fun s => 1/5-max 0 (q s-0.80)
  let μ := timeCentreChain (-1/2) (futureScales δ ρ l 0)
  let : IsProbabilityMeasure μ :=
    timeCentreChain_probability _ _ (futureScales_pos δ ρ l 0 hδ hρ)
  have hE : Dist (cv d heav) d := by simpa only [zero_add] using heav_dist.cv (hδ 0)
  have hqc : Continuous q := by
    simpa only [q,zero_add] using continuous_cosetScoreMaximum hr o h₂ hb v hv hE
      (cv_smooth (hδ 0) heav_dist.locInt) 0
  have hq (s : ℝ) : q s ≤ 1 := (cosetScoreMaximum_mem_Icc hr o h₂ _
    (isProb_mapDomain (· • o) (avg_prob hb hE hv s))).2
  have hf : Continuous f := continuous_const.sub (continuous_const.max (hqc.sub continuous_const))
  have hfn (s : ℝ) : 0 ≤ f s := sub_nonneg.mpr (max_le (by norm_num) (by linarith [hq s]))
  have hfm (s : ℝ) : f s ≤ 1/5 := sub_le_self _ (le_max_left _ _)
  let var := cosetJumpVariation o b v T d
  obtain ⟨hvar,hvarE⟩ := integral_cosetJumpVariation o b v T (hδ 0).le
  have hdom (s : ℝ) : f s ≤ var s/r := by
    have h := one_sub_initialScore_le_variation hr (hδ 0) h₂ o hb v hv T hT s
    change 1-q s ≤ var s/r at h
    exact (by dsimp only [f]; linarith [le_max_right 0 (q s-0.80)] : f s ≤ 1-q s).trans h
  have hfi : Integrable f := (hvar.div_const r).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun s => by simpa only [Real.norm_of_nonneg (hfn s)] using hdom s)
  have hav (s : ℝ) : 1/5-cosetLayerPotential o r δ ρ l 0 v b s = ∫ u, f (s+u) ∂μ := by
    have hi : Integrable (fun u => f (s+u)) μ := (integrable_const (1/5 : ℝ)).mono'
      (hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun u => by simpa only [Real.norm_of_nonneg (hfn _)] using hfm (s+u))
    have hg : Integrable (fun u => max 0 (q (s+u)-0.80)) μ := by
      convert (integrable_const (1/5 : ℝ)).sub hi using 1
      funext u
      change max 0 (q (s+u)-0.80) = 1/5-(1/5-max 0 (q (s+u)-0.80))
      ring
    change 1/5-(∫ u, max 0 (q (s+u)-0.80) ∂μ) = ∫ u, (1/5-max 0 (q (s+u)-0.80)) ∂μ
    rw [integral_sub (integrable_const _) hg,integral_const,Measure.real,
      measure_univ,ENNReal.toReal_one,one_smul]
  simp_rw [hav]
  have htot := integral_timeAverage_le (μ := μ) hf hfi hfn hab
  refine ⟨htot.1,htot.2.trans ((integral_mono hfi (hvar.div_const r) hdom).trans_eq ?_)⟩
  rw [integral_div,hvarE]
  ring

end Bost.LocallyCompact
