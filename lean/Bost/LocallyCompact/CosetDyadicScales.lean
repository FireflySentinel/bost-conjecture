module

public import Bost.LocallyCompact.CosetSpatialField
public import Bost.An.Conn.Concentration

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

def dyadicTimeScale (L n : ℝ) (j : ℕ) : ℝ := 2^j*(L/n)

theorem dyadicTimeScale_pos {L n : ℝ} (hL : 0 < L) (hn : 0 < n) (j : ℕ) :
    0 < dyadicTimeScale L n j := by unfold dyadicTimeScale; positivity

theorem dyadicTimeScale_succ (L n : ℝ) (j : ℕ) :
    dyadicTimeScale L n (j+1) = 2*dyadicTimeScale L n j := by
  rw [dyadicTimeScale,dyadicTimeScale,pow_succ]
  ring

theorem dyadicTimeScale_mono {L n : ℝ} (hL : 0 < L) (hn : 0 < n) :
    Monotone (dyadicTimeScale L n) := monotone_nat_of_le_succ fun j => by
  rw [dyadicTimeScale_succ]
  linarith [dyadicTimeScale_pos hL hn j]

theorem exists_dyadicTerminalScale {L n : ℝ} (hL : 0 < L) (hn : 0 < n) (h : L/n ≤ 1/32) :
    ∃ l : ℕ, (1/64:ℝ) < dyadicTimeScale L n l ∧ dyadicTimeScale L n l ≤ 1/32 ∧
      ∀ j, dyadicTimeScale L n j ≤ 1/32 ↔ j ≤ l := by
  have hd : 0 < L/n := by positivity
  obtain ⟨l,hl,hu⟩ := exists_nat_pow_near (x := (1/32)/(L/n)) (y := (2:ℝ))
    ((le_div_iff₀ hd).mpr (by simpa using h)) (by norm_num)
  have hl' : dyadicTimeScale L n l ≤ 1/32 := (le_div_iff₀ hd).mp hl
  have hu' : (1/32:ℝ) < dyadicTimeScale L n (l+1) := (div_lt_iff₀ hd).mp hu
  refine ⟨l,by rw [dyadicTimeScale_succ] at hu'; linarith,hl',fun j => ⟨?_,?_⟩⟩
  · intro hj
    by_contra! hjl
    exact hu'.not_ge ((dyadicTimeScale_mono hL hn hjl).trans hj)
  · intro hj
    exact (dyadicTimeScale_mono hL hn hj).trans hl'

theorem dyadicTimeScale_sum (L n : ℝ) (l : ℕ) :
    (∑ j ∈ Finset.range l, dyadicTimeScale L n j) = ((2:ℝ)^l-1)*(L/n) := by
  induction l with
  | zero => simp
  | succ l ih => rw [Finset.sum_range_succ,ih,dyadicTimeScale,pow_succ]; ring

theorem dyadicTimeScale_total {L n ρ : ℝ} (hL : 0 < L) (hn : 0 < n) (l : ℕ)
    (hl : dyadicTimeScale L n l ≤ 1/32) (hρ : ρ < 1/32) :
    ρ+(∑ j ∈ Finset.range (l+1), dyadicTimeScale L n j) < 1/8 := by
  rw [dyadicTimeScale_sum,pow_succ]
  have hd : 0 < L/n := by positivity
  unfold dyadicTimeScale at hl
  nlinarith only [hd,hl,hρ]

theorem cv_lipschitz_of_measurable {F : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hm : Measurable F) (hF : ∀ t, |F t| ≤ 1) (s t : ℝ) :
    |cv d F t-cv d F s| ≤ d⁻¹*Cmu 1*|t-s| := by
  have hLoc : LocallyIntegrable F := (continuous_const (y := (1:ℝ))).locallyIntegrable.mono
    hm.aestronglyMeasurable (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs,abs_one] using hF x)
  have hder := (cv_smooth hd hLoc).differentiable (by simp)
  have h (u : ℝ) : ‖deriv (cv d F) u‖ ≤ d⁻¹*Cmu 1 := by
    rw [Real.norm_eq_abs,← iteratedDeriv_one,cv_iter hd hLoc 1,← pow_one d⁻¹,← mo_iter_int hd 1]
    have hi := mo_iter_integrable hd 1
    have hj : Integrable (fun w => iteratedDeriv 1 (mo d) w * F (u-w)) :=
      hi.mul_bdd (c := 1) (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun w => hF (u-w))
    refine abs_integral_le_integral_abs.trans (integral_mono hj.abs hi.abs fun w => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hF (u-w))
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hder t) (fun t _ => h t) (mem_univ s) (mem_univ t)

section Score

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]

theorem centreScore_mapDomain (o : X) (r : ℝ) (P : G →₀ ℝ) (y : X) :
    centreScore r (P.mapDomain (· • o)) y = ev (fun g => centreWindow r (g • o) y) P := by
  unfold centreScore ev
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  rfl

theorem centreScore_cv_lipschitz (o : X) (r : ℝ) {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ)
    (hv : Monotone v) {E : ℝ → ℝ} {a d : ℝ} (hE : Dist E a)
    (hd : 0 < d) (y : X) (s t : ℝ) :
    |centreScore r ((avg (cv d E) v b t).mapDomain (· • o)) y-
      centreScore r ((avg (cv d E) v b s).mapDomain (· • o)) y| ≤ d⁻¹ * Cmu 1 * |t-s| := by
  let φ := fun g : G => centreWindow r (g • o) y
  let F := fun u => ev φ (avg E v b u)
  have he (u : ℝ) : centreScore r ((avg (cv d E) v b u).mapDomain (· • o)) y = cv d F u :=
    (centreScore_mapDomain o r _ y).trans (ev_avg_cv hb hE hd v φ u)
  have hm : Measurable F := by
    let T := (show {i | b i ≠ b (i+1)}.Finite from hb).toFinset
    have he (u : ℝ) : F u = φ (bL b)-∑ i ∈ T, E (u-v i)*(φ (b i)-φ (b (i+1))) := by
      change ev φ (avg E v b u) = _
      rw [ev_avg hb,finsum_eq_sum_of_support_subset _ (s := T)]
      intro i hi
      change i ∈ (show {j | b j ≠ b (j+1)}.Finite from hb).toFinset
      rw [Set.Finite.mem_toFinset]
      exact fun h => hi (by simp [h])
    have he' : F = fun u => φ (bL b)-∑ i ∈ T, E (u-v i)*(φ (b i)-φ (b (i+1))) := funext he
    rw [he']
    exact measurable_const.sub (Finset.measurable_sum _ fun i _ =>
      (hE.meas.comp (measurable_id.sub measurable_const)).mul_const _)
  have hF (u : ℝ) : |F u| ≤ 1 := by
    have hp := isProb_mapDomain (· • o) (avg_prob hb hE hv u)
    rw [show F u = centreScore r ((avg E v b u).mapDomain (· • o)) y from
      (centreScore_mapDomain o r _ y).symm]
    unfold centreScore Finsupp.sum
    rw [abs_of_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x) (centreWindow_nonneg r x y))]
    rw [← hp.2]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hp.1 x) (centreWindow_le_one r x y)
  rw [he t,he s]
  exact cv_lipschitz_of_measurable hd hm hF s t

end Score
end Bost.LocallyCompact
