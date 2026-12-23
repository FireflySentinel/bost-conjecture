module

public import Bost.An.Ops.Transport

@[expose] public section

noncomputable section
open Function MeasureTheory
open scoped ContDiff

namespace Bost.LocallyCompact

private theorem movingEndAt (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ 1 F.uncurry)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in u x..u y, F y t) (F x (u x) * deriv u x) x := by
  let G (y s : ℝ) := F y (u x+(u y-u x)*s)
  have hG : ContDiff ℝ 1 G.uncurry := hF.comp (contDiff_fst.prodMk
    (contDiff_const.add (((hu.comp contDiff_fst).sub contDiff_const).mul contDiff_snd)))
  have hI := (Bost.An.Ops.param G hG x (show (0:ℝ) ≤ 1 by norm_num)).1
  have hU := ((hu.differentiable one_ne_zero x).hasDerivAt).sub_const (u x)
  have h := hU.mul hI
  have hfactor : (fun y => (u y-u x) * ∫ s in (0:ℝ)..1, G y s) = fun y => ∫ t in u x..u y, F y t := by
    funext y
    have H := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (F y) (u y-u x) (u x)
    simpa [G, smul_eq_mul] using H
  change HasDerivAt (fun y => (u y-u x) * ∫ s in (0:ℝ)..1, G y s) _ x at h
  rw [hfactor] at h
  simpa [G, mul_comm] using h

theorem hasDerivAt_pathIntegral (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ 1 F.uncurry)
    (a b : ℝ → ℝ) (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (x : ℝ) (hx : a x ≤ b x) :
    HasDerivAt (fun y => ∫ s in a y..b y, F y s)
      ((∫ s in a x..b x, deriv (fun y => F y s) x) + F x (b x)*deriv b x - F x (a x)*deriv a x) x := by
  have hp := (Bost.An.Ops.param F hF x hx).1
  have h := (hp.add (movingEndAt F hF b hb x)).sub (movingEndAt F hF a ha x)
  convert h using 1
  funext y
  have hi (c d : ℝ) : IntervalIntegrable (F y) volume c d :=
    (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _), eq_sub_iff_add_eq,
    add_comm, intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

theorem hasDerivAt_pathLogTransport (A B : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ 1 A.uncurry) (hB : ContDiff ℝ 1 B.uncurry)
    (a b : ℝ → ℝ) (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (x : ℝ) (hx : a x ≤ b x) :
    let beta := fun s => deriv (A x) s - deriv (fun y => B y s) x
    let theta := fun u : ℝ → ℝ => A x (u x) + B x (u x)*deriv u x
    HasDerivAt (fun y => ∫ s in a y..b y, B y s)
      (theta b - theta a - ∫ s in a x..b x, beta s) x := by
  let beta := fun s => deriv (A x) s - deriv (fun y => B y s) x
  have hc : ContDiff ℝ 1 (A x) := hA.comp (contDiff_const.prodMk contDiff_id)
  have h1 := (hc.continuous_deriv le_rfl).intervalIntegrable (μ := volume) (a x) (b x)
  have h2 := (Bost.An.Ops.param B hB x hx).2.intervalIntegrable (μ := volume) (a x) (b x)
  have he := intervalIntegral.integral_deriv_eq_sub
    (fun t _ => hc.differentiable one_ne_zero t) h1
  have h := hasDerivAt_pathIntegral B hB a b ha hb x hx
  dsimp only
  rw [intervalIntegral.integral_sub h1 h2, he]
  convert h using 1
  ring

theorem pathCurvature_transgress (Bi Bj : ℝ → ℝ → ℝ)
    (hi : ContDiff ℝ 1 Bi.uncurry) (hj : ContDiff ℝ 1 Bj.uncurry)
    (ai bi aj bj : ℝ → ℝ) (hai : ContDiff ℝ 1 ai) (hbi : ContDiff ℝ 1 bi)
    (haj : ContDiff ℝ 1 aj) (hbj : ContDiff ℝ 1 bj) (xi xj : ℝ)
    (ha : aj xj = ai xi) (hb : bj xj = bi xi) (hab : ai xi ≤ bi xi)
    (Ω : ℝ → ℝ) (hΩ : ContDiff ℝ 1 Ω)
    (hclosed : ∀ s, deriv (fun i => Bj i s) xi - deriv (fun j => Bi j s) xj = deriv Ω s) :
    let endForm := fun (t di dj : ℝ) => Ω t + di*Bj xi t - dj*Bi xj t
    deriv (fun i => ∫ s in ai i..bi i, Bj i s) xi - deriv (fun j => ∫ s in aj j..bj j, Bi j s) xj =
      endForm (bi xi) (deriv bi xi) (deriv bj xj) - endForm (ai xi) (deriv ai xi) (deriv aj xj) := by
  have hxj : aj xj ≤ bj xj := by rwa [ha,hb]
  have hdi := (hasDerivAt_pathIntegral Bj hj ai bi hai hbi xi hab).deriv
  have hdj := (hasDerivAt_pathIntegral Bi hi aj bj haj hbj xj hxj).deriv
  have H := (Bost.An.Ops.param Bj hj xi hab).2.intervalIntegrable (μ := volume) (ai xi) (bi xi)
  have K := (Bost.An.Ops.param Bi hi xj hab).2.intervalIntegrable (μ := volume) (ai xi) (bi xi)
  have hFTC := intervalIntegral.integral_deriv_eq_sub (fun t _ => hΩ.differentiable one_ne_zero t)
    ((hΩ.continuous_deriv le_rfl).intervalIntegrable (ai xi) (bi xi))
  dsimp only
  rw [hdi, hdj, ha, hb]
  have he : (∫ s in ai xi..bi xi, deriv (fun i => Bj i s) xi) -
      (∫ s in ai xi..bi xi, deriv (fun j => Bi j s) xj) = Ω (bi xi)-Ω (ai xi) := by
    rw [← intervalIntegral.integral_sub H K]
    simp_rw [hclosed]
    exact hFTC
  linarith only [he]

theorem pathTransport_mul (B : ℝ → ℝ) (hB : Continuous B) (a b c : ℝ) :
    Real.exp (∫ s in a..c, B s) = Real.exp (∫ s in a..b, B s) * Real.exp (∫ s in b..c, B s) := by
  rw [← Real.exp_add, intervalIntegral.integral_add_adjacent_intervals
    (hB.intervalIntegrable _ _) (hB.intervalIntegrable _ _)]

end Bost.LocallyCompact
