module

public import Bost.An.Conn.Profile
public import Bost.LocallyCompact.CosetKineticEnergy
public import Bost.LocallyCompact.CosetTimeSampling
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace Bost.LocallyCompact

open Bost.An.Cn

theorem deriv_sq_le_of_nonneg {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hn : ∀ x, 0 ≤ f x)
    {C : ℝ} (hC : 0 < C) (hB : ∀ x, iteratedDeriv 2 f x ≤ C) (x : ℝ) :
    (deriv f x)^2 ≤ 2*C*f x := by
  by_cases hx : deriv f x = 0
  · simp only [hx,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg (by norm_num) hC.le) (hn x)
  let y := x-deriv f x/C
  have hxy : x ≠ y := by
    intro e
    have hh : deriv f x/C = 0 := by dsimp [y] at e; linarith
    exact hx ((div_eq_zero_iff.mp hh).resolve_right hC.ne')
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hxy hf.contDiffOn
  have hEval : taylorWithinEval f 1 (uIcc x y) x y = f x + (y-x)*deriv f x := by
    rw [show (1:ℕ) = 0+1 by rfl, taylorWithinEval_succ,taylor_within_zero_eval]
    simp only [Nat.zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one,
      smul_eq_mul, iteratedDerivWithin_one]
    rw [((hf.differentiable (by norm_num)) x).derivWithin ((uniqueDiffOn_uIcc hxy) x left_mem_uIcc)]
    norm_num
  rw [hEval] at hz
  norm_num at hz
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hB z) (sq_nonneg (y-x)))
    (by norm_num : (0:ℝ) ≤ 2)
  have hub : f y ≤ f x+(y-x)*deriv f x+C*(y-x)^2/2 := by linarith only [hz,hh]
  have hY : y-x = -(deriv f x/C) := by dsimp [y]; ring
  rw [hY] at hub
  have hrew : f x + -(deriv f x/C)*deriv f x+C*(-(deriv f x/C))^2/2 =
      f x-(deriv f x)^2/(2*C) := by field_simp [hC.ne']; ring
  rw [hrew] at hub
  have hh' : (deriv f x)^2/(2*C) ≤ f x := sub_nonneg.mp ((hn y).trans hub)
  exact ((div_le_iff₀ (by positivity : 0 < 2*C)).mp hh').trans_eq (by ring)

theorem mollifierFisher_memLp {d : ℝ} (hd : 0 < d) :
    MemLp (fun t => deriv (mo d) t/Real.sqrt (mo d t)) 2 volume := by
  obtain ⟨C,hC,hB⟩ := (mo_supp hd).exists_bound_iteratedFDeriv (mo_smooth d) 2
  have hD (t : ℝ) : iteratedDeriv 2 (mo d) t ≤ C+1 := by
    have h := hB 2 le_rfl t
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
    exact (le_abs_self _).trans (by rw [Real.norm_eq_abs] at h; linarith)
  have hG := deriv_sq_le_of_nonneg (mo_smooth d (n := 2)) (mo_nonneg hd)
    (show 0 < C+1 by linarith) hD
  have hF : HasCompactSupport (fun t => deriv (mo d) t/Real.sqrt (mo d t)) := by
    apply (mo_supp hd).mono
    intro t ht
    by_contra hn
    exact ht (by simp [Function.notMem_support.mp hn])
  have hmeas : Measurable fun t => deriv (mo d) t/Real.sqrt (mo d t) :=
    ((mo_smooth d (n := ⊤)).continuous_deriv (by simp)).measurable.div
      ((mo_cont d).measurable.sqrt)
  refine hF.memLp_of_bound hmeas.aestronglyMeasurable (Real.sqrt (2*(C+1))) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  by_cases hz : mo d t = 0
  · simp only [hz,Real.sqrt_zero,div_zero,zero_pow (by decide : 2 ≠ 0)]
    linarith
  · rw [div_pow,Real.sq_sqrt (mo_nonneg hd t)]
    exact (div_le_iff₀ (lt_of_le_of_ne (mo_nonneg hd t) (Ne.symm hz))).mpr (hG t)

theorem deriv_mollifier_zero {d : ℝ} (hd : 0 < d) {t : ℝ} (ht : mo d t = 0) :
    deriv (mo d) t = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Filter.Eventually.of_forall fun u => ht ▸ mo_nonneg hd u

theorem mollifierFisher_pos {d : ℝ} (hd : 0 < d) :
    0 < ∫ t, (deriv (mo d) t)^2/(mo d t) := by
  let F := fun t => (deriv (mo d) t)^2/(mo d t)
  have hn (t : ℝ) : 0 ≤ F t := div_nonneg (sq_nonneg _) (mo_nonneg hd t)
  have hi : Integrable F := by
    convert (mollifierFisher_memLp hd).integrable_sq using 1
    funext t
    rw [div_pow, Real.sq_sqrt (mo_nonneg hd t)]
  refine lt_of_le_of_ne (integral_nonneg hn) fun hz => ?_
  have haz : ∀ᵐ t ∂volume, F t = 0 := (integral_eq_zero_iff_of_nonneg hn hi).mp hz.symm
  have hdaz : deriv (mo d) =ᵐ[volume] 0 := by
    filter_upwards [haz] with t ht
    by_cases h : mo d t = 0
    · exact deriv_mollifier_zero hd h
    · have hs : (deriv (mo d) t)^2 = 0 := (div_eq_zero_iff.mp ht).resolve_right h
      have he := (sq_eq_zero_iff (a := deriv (mo d) t)).mp hs
      exact he
  have hct : Continuous (deriv (mo d)) := (mo_smooth d (n := ⊤)).continuous_deriv (by simp)
  have hde : deriv (mo d) = 0 := (hct.ae_eq_iff_eq volume continuous_zero).mp hdaz
  have hm (t : ℝ) : mo d t = 0 := by
    have h := intervalIntegral.integral_deriv_eq_sub
      (fun x (_ : x ∈ uIcc d t) => (mo_smooth d (n := ⊤)).differentiable (by simp) x)
      (hct.intervalIntegrable d t)
    rw [hde] at h
    change (∫ _ : ℝ in d..t, (0:ℝ)) = mo d t-mo d d at h
    rw [intervalIntegral.integral_zero,mo_zero (x := d) hd (by rw [abs_of_pos hd]),sub_zero] at h
    exact h.symm
  have h := mo_int hd
  simp_rw [hm,integral_zero] at h
  exact zero_ne_one h

theorem integral_mollifier_deriv_eq_zero {d : ℝ} (hd : 0 < d) : (∫ t, deriv (mo d) t) = 0 := by
  have he : (∫ t, deriv (mo d) t) = ∫ t in -d..d, deriv (mo d) t := by
    rw [intervalIntegral.integral_of_le (by linarith : -d ≤ d)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    apply deriv_mollifier_zero hd (mo_zero hd ?_)
    rw [le_abs]
    by_contra! h
    exact ht ⟨by linarith [h.2],h.1.le⟩
  have hc : Continuous (deriv (mo d)) := (mo_smooth d (n := ⊤)).continuous_deriv (by simp)
  rw [he,intervalIntegral.integral_deriv_eq_sub (fun x _ => (mo_smooth d (n := ⊤)).differentiable (by simp) x)
    (hc.intervalIntegrable _ _),mo_zero hd (by rw [abs_of_pos hd]),
    mo_zero hd (by rw [abs_neg,abs_of_pos hd]),sub_self]

theorem hasDerivAt_mollifier_convolution {d : ℝ} (hd : 0 < d) (Y : ℝ → ℝ) (x : ℝ)
    (hYm : Measurable Y) {M : ℝ} (hY : ∀ t, |Y t| ≤ M) :
    HasDerivAt (fun s => ∫ t, mo d (s-t)*Y t) (∫ t, deriv (mo d) (x-t)*Y t) x := by
  have hc : Continuous (deriv (mo d)) := (mo_smooth d (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support (mo_supp hd).deriv
  exact hasDerivAt_terminalConvolution (mo d) (deriv (mo d)) Y x d C M hd.le
    (fun t => ((mo_smooth d (n := ⊤)).differentiable (by simp) t).hasDerivAt) hc
    (fun t ht => mo_zero hd ht.le) (fun t ht => deriv_mollifier_zero hd (mo_zero hd ht.le))
    (fun t => by simpa only [Real.norm_eq_abs] using hC t) hYm hY

theorem terminalTimeSample_velocity_bound {I : Type*} [Fintype I] {d : ℝ} (hd : 0 < d)
    (Y : ℝ → I → ℝ) (hYm : ∀ i, Measurable fun t => Y t i) {B : ℝ} (hB : 0 ≤ B)
    (hY : ∀ t i, |Y t i| ≤ B) (x : ℝ) :
    let M := fun x i => ∫ t, Y t i ∂timeSample d x
    let J := ∫ t, (deriv (mo d) t)^2/(mo d t)
    (∑ i, (deriv (fun x => M x i) x)^2) ≤ J *
      ((∑ i, ∫ t, (Y t i)^2 ∂timeSample d x) - ∑ i, (M x i)^2) := by
  dsimp only
  let : Fact (0 < d) := ⟨hd⟩
  let w := fun t => mo d (x-t)
  let dw := fun t => deriv (mo d) (x-t)
  let M := fun i => ∫ t, Y t i ∂timeSample d x
  let J := ∫ t, (deriv (mo d) t)^2/(mo d t)
  let e := volume.measurePreserving_sub_left x
  have hw : Integrable w := e.integrable_comp_of_integrable (mo_integrable hd)
  have hwp : (∫ t, w t) = 1 := (integral_sub_left_eq_self (mo d) volume x).trans (mo_int hd)
  have hdw : Integrable dw := by
    simpa only [dw,iteratedDeriv_one,Function.comp_def] using
      e.integrable_comp_of_integrable (mo_iter_integrable hd 1)
  have hdw₀ : (∫ t, dw t) = 0 :=
    (integral_sub_left_eq_self (deriv (mo d)) volume x).trans (integral_mollifier_deriv_eq_zero hd)
  have hF : MemLp (fun t => dw t/Real.sqrt (w t)) 2 volume :=
    (mollifierFisher_memLp hd).comp_measurePreserving e
  have hJ : (∫ t, (dw t)^2/(w t)) = J :=
    integral_sub_left_eq_self (fun t : ℝ => (deriv (mo d) t)^2/(mo d t)) volume x
  have hreal : (timeSample d x).real univ = 1 := by rw [Measure.real,measure_univ,ENNReal.toReal_one]
  have hM (i : I) : ‖M i‖ ≤ B := by
    simpa only [M,hreal,mul_one] using norm_integral_le_of_norm_le_const (μ := timeSample d x)
      (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hY t i)
  have hq (t : ℝ) (i : I) : |Y t i-M i| ≤ 2*B :=
    (abs_sub _ _).trans ((add_le_add (hY t i) (by simpa only [← Real.norm_eq_abs] using hM i)).trans_eq (by ring))
  have hw_nn (t : ℝ) : 0 ≤ w t := mo_nonneg hd _
  have hW (i : I) : MemLp (fun t => Real.sqrt (w t)*(Y t i-M i)) 2 volume := by
    have hm : Measurable w := (mo_cont d).measurable.comp (measurable_const.sub measurable_id)
    apply (memLp_two_iff_integrable_sq (hm.sqrt.mul ((hYm i).sub measurable_const)).aestronglyMeasurable).mpr
    change Integrable (fun t => (Real.sqrt (w t)*(Y t i-M i))^2) (volume : Measure ℝ)
    have he (t : ℝ) : (Real.sqrt (w t)*(Y t i-M i))^2 = w t*(Y t i-M i)^2 := by
      rw [mul_pow,Real.sq_sqrt (hw_nn t)]
    simp_rw [he]
    refine (hw.mul_const ((2*B)^2)).mono'
      (hm.mul (((hYm i).sub measurable_const).pow_const _)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn t) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (hw_nn t)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*B)).mpr (hq t i)
  have hI (i : I) : Integrable (fun t => w t*Y t i) := hw.mul_bdd (c := B)
    (hYm i).aestronglyMeasurable (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hY t i)
  have hI' (i : I) : Integrable (fun t => w t*(Y t i)^2) := hw.mul_bdd (c := B^2)
    ((hYm i).pow_const _).aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hY t i))
  have hdI (i : I) : Integrable (fun t => dw t*Y t i) := hdw.mul_bdd (c := B)
    (hYm i).aestronglyMeasurable (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hY t i)
  have hdM (i : I) : deriv (fun x => ∫ t, Y t i ∂timeSample d x) x = ∫ t, dw t*Y t i := by
    simp_rw [integral_timeSample hd]
    exact (hasDerivAt_mollifier_convolution hd _ x (hYm i) (fun t => hY t i)).deriv
  have hvar := terminalVariance_eq w Y M hw hwp hI hI' (fun i => (integral_timeSample hd x (fun t => Y t i)).symm)
  have hvel := terminalVelocity_sq_le w dw Y M hw_nn (fun t hz => deriv_mollifier_zero hd hz) hF hW
  simp_rw [← terminalVelocity_center dw Y M hdw hdw₀ hdI] at hvel
  rw [hvar,hJ] at hvel
  simp_rw [hdM,integral_timeSample hd]
  simpa only [M,w,J,integral_timeSample hd] using hvel

end Bost.LocallyCompact
