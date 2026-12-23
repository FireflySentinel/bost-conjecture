module

public import Bost.KK.Bott11.Plane.Fourier
public import Bost.KK.BottResolvent
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
open scoped ENNReal BoundedContinuousFunction InnerProductSpace Topology
open MeasureTheory Filter ContinuousLinearMap

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

abbrev lam (t : ℝ) := Real.sqrt (1+t^2)
theorem lam_pos (t : ℝ) : 0 < lam t := Real.sqrt_pos.2 (by positivity)
theorem lam_sq (t : ℝ) : lam t^2 = 1+t^2 := Real.sq_sqrt (by positivity)
theorem lam_ge_one (t : ℝ) : 1 ≤ lam t := by
  have h := lam_sq t
  nlinarith [lam_pos t]

def rSym (j : Fin 2) (t : ℝ) : Euc →ᵇ ℂ := rSymbol (lam t) (lam_pos t) j

def rFamily (j : Fin 2) (t : ℝ) : H →L[ℂ] H := multiplier (rSym j t)

theorem rSym_sub_bound (j : Fin 2) (t u : ℝ) : ‖rSym j t-rSym j u‖ ≤ |u^2-t^2| := by
  apply (BoundedContinuousFunction.norm_le (abs_nonneg _)).2
  intro x
  change ‖rVal (lam t) j x-rVal (lam u) j x‖ ≤ _
  have he : rVal (lam t) j x-rVal (lam u) j x = ((u^2-t^2 : ℝ):ℂ)*rVal (lam t) j x / (denom (lam u) x : ℂ) := by
    unfold rVal
    have ht : (denom (lam t) x : ℂ) ≠ 0 := by exact_mod_cast (denom_pos (lam_pos t) x).ne'
    have hu : (denom (lam u) x : ℂ) ≠ 0 := by exact_mod_cast (denom_pos (lam_pos u) x).ne'
    push_cast
    field_simp [ht,hu]
    simp only [denom,lam_sq,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one]
    ring
  rw [he,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (denom_pos (lam_pos u) x)]
  have ht : ‖rVal (lam t) j x‖ ≤ 1 := (rVal_bound (lam_pos t) j x).trans ((div_le_one (lam_pos t)).2 (lam_ge_one t))
  have hu : 1 ≤ denom (lam u) x := by rw [denom,lam_sq]; linarith [sq_nonneg u,sq_nonneg ‖freq x‖]
  apply (div_le_iff₀ (denom_pos (lam_pos u) x)).2
  exact mul_le_mul_of_nonneg_left (ht.trans hu) (abs_nonneg _)

theorem continuous_rSym (j : Fin 2) : Continuous (rSym j) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hc : Continuous (fun u : ℝ => |t^2-u^2|) := by fun_prop
  have h : ∀ᶠ u in 𝓝 t, |t^2-u^2| < ε := (hc.tendsto t).eventually_lt_const (by simpa using hε)
  filter_upwards [h] with u hu
  rw [dist_eq_norm]
  exact (rSym_sub_bound j u t).trans_lt hu

def multiplierLinear : (Euc →ᵇ ℂ) →L[ℂ] (H →L[ℂ] H) :=
  multiplierHom.toLinearMap.mkContinuous 1 (fun f => (multiplier_norm f).trans_eq (one_mul _).symm)

theorem continuous_rFamily (j : Fin 2) : Continuous (rFamily j) := multiplierLinear.continuous.comp (continuous_rSym j)

def cutoffSym (j : Fin 2) (b : ℝ) : Euc →ᵇ ℂ := ((2/Real.pi : ℝ):ℂ) • ∫ t in 0..b,rSym j t

theorem cutoff_rFamily (j : Fin 2) (b : ℝ) : BottResolvent.cutoff (rFamily j) b = multiplier (cutoffSym j b) := by
  change ((2/Real.pi : ℝ):ℂ) • (∫ t in 0..b,multiplierLinear (rSym j t)) = multiplierLinear (_)
  unfold cutoffSym
  rw [map_smul,← multiplierLinear.intervalIntegral_comp_comm ((continuous_rSym j).intervalIntegrable 0 b)]

theorem cutoffSym_apply (j : Fin 2) (b : ℝ) (x : Euc) :
    cutoffSym j b x = ((2/Real.pi*Real.arctan (b/Real.sqrt (denom 1 x)):ℝ):ℂ)*fVal j x := by
  let d := Real.sqrt (denom 1 x)
  have hd : 0 < d := Real.sqrt_pos.2 (denom_pos zero_lt_one x)
  have hd2 : d^2 = denom 1 x := Real.sq_sqrt (denom_pos zero_lt_one x).le
  change (BoundedContinuousFunction.evalCLM ℂ x) (((2/Real.pi : ℝ):ℂ) • ∫ t in 0..b,rSym j t) = _
  rw [map_smul,← (BoundedContinuousFunction.evalCLM ℂ x).intervalIntegral_comp_comm ((continuous_rSym j).intervalIntegrable 0 b)]
  change ((2/Real.pi : ℝ):ℂ) * (∫ t in 0..b,rVal (lam t) j x) = _
  have hfun (t : ℝ) : rVal (lam t) j x = ((1/d^2 * (1+(t/d)^2)⁻¹ : ℝ):ℂ)*((freq x j:ℝ):ℂ)*Complex.I := by
    have hh : d^2*(1+(t/d)^2) = denom (lam t) x := by
      field_simp [hd.ne']
      simp only [denom,lam_sq] at *
      linear_combination hd2
    have hn : (1+(t/d)^2 : ℝ) ≠ 0 := by positivity
    have he : freq x j/denom (lam t) x = (1/d^2 * (1+(t/d)^2)⁻¹)*freq x j := by
      rw [← hh]
      field_simp [hd.ne',hn]
    unfold rVal
    rw [he]
    push_cast
    rfl
  simp_rw [hfun,intervalIntegral.integral_mul_const]
  have hpos (t : ℝ) : (1+(t/d)^2) ≠ 0 := by positivity
  have hcont : Continuous (fun t : ℝ => 1/d^2 * (1+(t/d)^2)⁻¹) := continuous_const.mul ((continuous_const.add ((continuous_id.div_const d).pow 2)).inv₀ hpos)
  have hcast := Complex.ofRealCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 b)
  change (∫ t in 0..b, ((1/d^2 * (1+(t/d)^2)⁻¹ : ℝ):ℂ)) = ((∫ t in 0..b, 1/d^2 * (1+(t/d)^2)⁻¹ : ℝ):ℂ) at hcast
  rw [hcast,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div (fun t : ℝ => (1+t^2)⁻¹) hd.ne',zero_div,integral_inv_one_add_sq,Real.arctan_zero,sub_zero]
  unfold fVal
  simp only [smul_eq_mul]
  change _ = ((2/Real.pi * Real.arctan (b/d):ℝ):ℂ)*(((freq x j/d:ℝ):ℂ)*Complex.I)
  push_cast
  field_simp [show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne']


theorem cutoffSym_bound (j : Fin 2) (b : ℝ) (hb : 0 ≤ b) (x : Euc) : ‖cutoffSym j b x‖ ≤ 1 := by
  rw [cutoffSym_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hA : 0 ≤ Real.arctan (b/Real.sqrt (denom 1 x)) := Real.arctan_nonneg.2 (div_nonneg hb (Real.sqrt_nonneg _))
  have hB : 2/Real.pi*Real.arctan (b/Real.sqrt (denom 1 x)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two (b/Real.sqrt (denom 1 x))).le (by positivity : 0 ≤ 2/Real.pi)
    convert h using 1
    field_simp [Real.pi_ne_zero]
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul hB (fVal_bound j x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem cutoffSym_tendsto (j : Fin 2) (x : Euc) : Tendsto (fun b : ℝ => cutoffSym j b x) atTop (𝓝 (fVal j x)) := by
  have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const (Real.sqrt_pos.2 (denom_pos zero_lt_one x)))
  have h' := ((continuous_const.mul continuous_id : Continuous (fun z : ℝ => 2/Real.pi*z)).tendsto _).comp h
  have h'' := ((Complex.continuous_ofReal.mul_const (fVal j x)).tendsto _).comp h'
  simpa [cutoffSym_apply,show 2/Real.pi * (Real.pi/2) = 1 by field_simp [Real.pi_ne_zero],Function.comp_def] using h''

theorem norm_sq_integral (v : H) : ‖v‖^2 = ∫ x, ‖v x‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),MeasureTheory.L2.inner_def,← integral_re (MeasureTheory.L2.integrable_inner v v)]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_self_eq_norm_sq_to_K]
  change Complex.re (((‖v x‖:ℝ):ℂ)^2) = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem cutoff_strong_complex (j : Fin 2) (v : H) :
    Tendsto (fun b : ℝ => BottResolvent.cutoff (rFamily j) b v) atTop (𝓝 (diracCoord j v)) := by
  let w := fourierEquiv v
  have hI : Tendsto (fun b : ℝ => ∫ x, ‖(cutoffSym j b x-fVal j x)*w x‖^2) atTop (𝓝 0) := by
    have hD := tendsto_integral_filter_of_dominated_convergence (F := fun b : ℝ => fun x => ‖(cutoffSym j b x-fVal j x)*w x‖^2) (f := fun _ : Euc => (0:ℝ)) (l := atTop) (μ := volume) (fun x => 4*‖w x‖^2) ?_ ?_ ?_ ?_
    · simpa using hD
    · exact .of_forall fun b => (((cutoffSym j b).continuous.sub (fSymbol j).continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable w)).norm.pow 2
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
      exact .of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
        have h := (norm_sub_le (cutoffSym j b x) (fVal j x)).trans (by linarith [cutoffSym_bound j b hb x,fVal_bound j x] : ‖cutoffSym j b x‖ + ‖fVal j x‖ ≤ 2)
        exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (cutoffSym j b x-fVal j x)]) (sq_nonneg _)
    · exact ((Lp.memLp w).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)).const_mul 4
    · exact .of_forall fun x => by
        have h := ((cutoffSym_tendsto j x).sub (tendsto_const_nhds (x := fVal j x))).mul (tendsto_const_nhds (x := w x))
        simpa using h.norm.pow 2
  have he (b : ℝ) : ‖BottResolvent.cutoff (rFamily j) b v-diracCoord j v‖^2 = ∫ x, ‖(cutoffSym j b x-fVal j x)*w x‖^2 := by
    rw [← fourierEquiv.norm_map _,norm_sq_integral,cutoff_rFamily,map_sub]
    apply integral_congr_ae
    filter_upwards [multiplier_ae (cutoffSym j b) v,multiplier_ae (fSymbol j) v,Lp.coeFn_sub (fourierEquiv (multiplier (cutoffSym j b) v)) (fourierEquiv (diracCoord j v))] with x h h1 h2
    rw [h2,Pi.sub_apply,h]
    change ‖cutoffSym j b x * w x-fourierEquiv (multiplier (fSymbol j) v) x‖^2 = _
    rw [h1,sub_mul]
    rfl
  have hh : Tendsto (fun b : ℝ => ‖BottResolvent.cutoff (rFamily j) b v-diracCoord j v‖^2) atTop (𝓝 0) := by simp_rw [he]; exact hI
  have hh' := Real.continuous_sqrt.continuousAt.tendsto.comp hh
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := (Metric.tendsto_nhds.1 hh') ε hε
  filter_upwards [h] with b hb
  simpa [Real.sqrt_sq_eq_abs,dist_eq_norm] using hb

end Bost.KK.Bott11.Plane
