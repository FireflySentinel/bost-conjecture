module
public import Bost.KK.BottOscillatorActual
public import Bost.KK.BottResolvent
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Group.Tannery
@[expose] public section
noncomputable section
open scoped InnerProductSpace ENNReal Topology
open ContinuousLinearMap Filter MeasureTheory
namespace Bost.KK.BottOscillator
variable (𝕜 : Type) [RCLike 𝕜]
set_option backward.isDefEq.respectTransparency false

abbrev lam (t : ℝ) := Real.sqrt (1+t^2)
theorem lam_pos (t : ℝ) : 0 < lam t := Real.sqrt_pos.mpr (by positivity)
theorem lam_sq (t : ℝ) : lam t ^ 2 = 1+t^2 := Real.sq_sqrt (by positivity)
theorem lam_ge_one (t : ℝ) : 1 ≤ lam t := by nlinarith [lam_sq t,lam_pos t]

def qFamily (t : ℝ) := Q 𝕜 (lam t) (lam_pos t)
def rFamily (t : ℝ) := R 𝕜 (lam t) (lam_pos t)

theorem qFamily_bound (t : ℝ) : ‖qFamily 𝕜 t‖ ≤ 1 := by
  apply (Q_norm 𝕜 _ _).trans
  rw [lam_sq]
  exact inv_le_one_of_one_le₀ (by nlinarith)

theorem rFamily_bound (t : ℝ) : ‖rFamily 𝕜 t‖ ≤ 1 :=
  (R_norm 𝕜 _ _).trans (inv_le_one_of_one_le₀ (lam_ge_one t))

theorem qFamily_difference (t u : ℝ) : qFamily 𝕜 t-qFamily 𝕜 u =
    ((u^2-t^2 : ℝ) : 𝕜) • (qFamily 𝕜 t * qFamily 𝕜 u) := by
  ext1 x
  apply lp.ext; funext n
  change Q 𝕜 (lam t) (lam_pos t) x n - Q 𝕜 (lam u) (lam_pos u) x n =
    ((u^2-t^2 : ℝ) : 𝕜) • Q 𝕜 (lam t) (lam_pos t) (Q 𝕜 (lam u) (lam_pos u) x) n
  simp only [Q_apply,lam_sq,RCLike.real_smul_eq_coe_smul (K:=𝕜),← sub_smul,smul_smul]
  push_cast
  congr 1
  have ht : 0 < 1+t^2+energy n := by linarith [energy_nonneg n,sq_nonneg t]
  have hu : 0 < 1+u^2+energy n := by linarith [energy_nonneg n,sq_nonneg u]
  exact_mod_cast (show (1+t^2+energy n)⁻¹ - (1+u^2+energy n)⁻¹ =
    (u^2-t^2) * ((1+t^2+energy n)⁻¹ * (1+u^2+energy n)⁻¹) by
      field_simp [ht.ne',hu.ne']; ring)

theorem rFamily_difference (t u : ℝ) : rFamily 𝕜 t-rFamily 𝕜 u =
    ((u^2-t^2 : ℝ) : 𝕜) • (rFamily 𝕜 t * qFamily 𝕜 u) := by
  ext1 x
  apply lp.ext; funext n
  change R 𝕜 (lam t) (lam_pos t) x n - R 𝕜 (lam u) (lam_pos u) x n =
    ((u^2-t^2 : ℝ) : 𝕜) • R 𝕜 (lam t) (lam_pos t) (Q 𝕜 (lam u) (lam_pos u) x) n
  simp only [R_apply,Q_apply,lam_sq,RCLike.real_smul_eq_coe_smul (K:=𝕜),map_smul,← sub_smul,smul_smul]
  push_cast
  congr 1
  have ht : 0 < 1+t^2+energy n := by linarith [energy_nonneg n,sq_nonneg t]
  have hu : 0 < 1+u^2+energy n := by linarith [energy_nonneg n,sq_nonneg u]
  exact_mod_cast (show (1+t^2+energy n)⁻¹ - (1+u^2+energy n)⁻¹ =
    (u^2-t^2) * ((1+t^2+energy n)⁻¹ * (1+u^2+energy n)⁻¹) by
      field_simp [ht.ne',hu.ne']; ring)

theorem qFamily_sub_bound (t u : ℝ) : ‖qFamily 𝕜 t-qFamily 𝕜 u‖ ≤ |u^2-t^2| := by
  rw [qFamily_difference,norm_smul,RCLike.norm_ofReal]
  have h : ‖qFamily 𝕜 t*qFamily 𝕜 u‖ ≤ 1 :=
    ((qFamily 𝕜 t).opNorm_comp_le (qFamily 𝕜 u)).trans ((mul_le_mul (qFamily_bound 𝕜 t) (qFamily_bound 𝕜 u) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (mul_one _)

theorem rFamily_sub_bound (t u : ℝ) : ‖rFamily 𝕜 t-rFamily 𝕜 u‖ ≤ |u^2-t^2| := by
  rw [rFamily_difference,norm_smul,RCLike.norm_ofReal]
  have h : ‖rFamily 𝕜 t*qFamily 𝕜 u‖ ≤ 1 :=
    ((rFamily 𝕜 t).opNorm_comp_le (qFamily 𝕜 u)).trans ((mul_le_mul (rFamily_bound 𝕜 t) (qFamily_bound 𝕜 u) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (mul_one _)

theorem continuous_qFamily : Continuous (qFamily 𝕜) := by
  rw [continuous_iff_continuousAt]
  intro t
  change Tendsto _ (𝓝 t) (𝓝 _)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hc : Continuous (fun u : ℝ => |t^2-u^2|) := by fun_prop
  filter_upwards [(hc.tendsto t).eventually_lt_const (by simpa using hε)] with u hu
  rw [dist_eq_norm]
  exact (qFamily_sub_bound 𝕜 u t).trans_lt hu

theorem continuous_rFamily : Continuous (rFamily 𝕜) := by
  rw [continuous_iff_continuousAt]
  intro t
  change Tendsto _ (𝓝 t) (𝓝 _)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hc : Continuous (fun u : ℝ => |t^2-u^2|) := by fun_prop
  filter_upwards [(hc.tendsto t).eventually_lt_const (by simpa using hε)] with u hu
  rw [dist_eq_norm]
  exact (rFamily_sub_bound 𝕜 u t).trans_lt hu

local instance : NormedSpace ℝ (OscillatorSpace 𝕜) := NormedSpace.restrictScalars ℝ 𝕜 _
local instance : NormedSpace ℝ (ActualSpace 𝕜) := NormedSpace.restrictScalars ℝ 𝕜 _
local instance (n : Level) : NormedSpace ℝ (Block 𝕜 n) := NormedSpace.restrictScalars ℝ 𝕜 _

theorem cutoff_coord (b : ℝ) (x : OscillatorSpace 𝕜) (n : Level) :
    BottResolvent.cutoff (rFamily 𝕜) b x n =
      ((2/Real.pi*Real.arctan (b/Real.sqrt (1+energy n)):ℝ):𝕜) • blockTransform 𝕜 n (x n) := by
  let d := Real.sqrt (1+energy n)
  have hd : 0 < d := Real.sqrt_pos.mpr (by linarith [energy_nonneg n])
  have hd2 : d^2 = 1+energy n := Real.sq_sqrt (by linarith [energy_nonneg n])
  let E := lp.evalCLM 𝕜 (fun n : Level => Block 𝕜 n) 2 n
  rw [BottResolvent.cutoff_apply _ (continuous_rFamily 𝕜)]
  change E (((2/Real.pi : ℝ):𝕜) • ∫ t in 0..b,rFamily 𝕜 t x) = _
  rw [map_smul,← E.intervalIntegral_comp_comm ((continuous_rFamily 𝕜).clm_apply continuous_const |>.intervalIntegrable 0 b)]
  have hfun (t : ℝ) : E (rFamily 𝕜 t x) = ((1/d^2 * (1+(t/d)^2)⁻¹ : ℝ):𝕜) • blockOperator 𝕜 n (x n) := by
    change (lam t^2+energy n)⁻¹ • blockOperator 𝕜 n (x n) = _
    rw [lam_sq,RCLike.real_smul_eq_coe_smul (K:=𝕜)]
    congr 1
    have hh : d^2*(1+(t/d)^2) = 1+t^2+energy n := by field_simp; nlinarith
    exact_mod_cast (show (1+t^2+energy n)⁻¹ = 1/d^2 * (1+(t/d)^2)⁻¹ by
      rw [← hh]; field_simp)
  simp_rw [hfun]
  have hi := intervalIntegral.integral_smul_const (a:=0) (b:=b) (μ:=volume)
    (fun t : ℝ => ((1/d^2 * (1+(t/d)^2)⁻¹ : ℝ):𝕜)) (blockOperator 𝕜 n (x n))
  refine (congrArg (fun y : Block 𝕜 n => ((2/Real.pi : ℝ):𝕜) • y) hi).trans ?_
  rw [RCLike.intervalIntegral_ofReal,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t : ℝ => (1+t^2)⁻¹) hd.ne',zero_div,
    integral_inv_one_add_sq,Real.arctan_zero,sub_zero]
  rw [blockTransform,smul_apply,smul_smul,smul_smul]
  congr 1
  push_cast
  rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),smul_eq_mul]
  change (2:𝕜)/(Real.pi:𝕜) * (1/(d:𝕜)^2*((d:𝕜)*(Real.arctan (b/d):𝕜))) =
    (2:𝕜)/(Real.pi:𝕜)*(Real.arctan (b/d):𝕜)*(d:𝕜)⁻¹
  field_simp [show (d:𝕜) ≠ 0 by exact_mod_cast hd.ne']


theorem cutoff_coord_tendsto (x : OscillatorSpace 𝕜) (n : Level) :
    Tendsto (fun b : ℝ => BottResolvent.cutoff (rFamily 𝕜) b x n) atTop
      (𝓝 (boundedTransform 𝕜 x n)) := by
  have hd : 0 < Real.sqrt (1+energy n) := Real.sqrt_pos.mpr (by linarith [energy_nonneg n])
  have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hd)
  have h' := ((continuous_const.mul continuous_id : Continuous (fun z : ℝ => 2/Real.pi*z)).tendsto _).comp h
  have h'' := (((RCLike.continuous_ofReal (K:=𝕜)).smul (continuous_const : Continuous fun _ : ℝ => blockTransform 𝕜 n (x n)) :
    Continuous (fun r : ℝ => (r:𝕜) • blockTransform 𝕜 n (x n))).tendsto _).comp h'
  change Tendsto (fun b : ℝ => ((2/Real.pi*Real.arctan (b/Real.sqrt (1+energy n)):ℝ):𝕜) • blockTransform 𝕜 n (x n)) atTop
    (𝓝 (((2/Real.pi*(Real.pi/2):ℝ):𝕜) • blockTransform 𝕜 n (x n))) at h''
  simpa only [cutoff_coord,boundedTransform_apply,
    show 2/Real.pi*(Real.pi/2)=1 by field_simp [Real.pi_ne_zero],RCLike.ofReal_one,one_smul] using h''

theorem cutoff_coord_bound (b : ℝ) (hb : 0 ≤ b) (x : OscillatorSpace 𝕜) (n : Level) :
    ‖BottResolvent.cutoff (rFamily 𝕜) b x n‖ ≤ ‖x n‖ := by
  rw [cutoff_coord,norm_smul,RCLike.norm_ofReal]
  have hA : 0 ≤ Real.arctan (b/Real.sqrt (1+energy n)) :=
    Real.arctan_nonneg.mpr (div_nonneg hb (Real.sqrt_nonneg _))
  have hB : 2/Real.pi*Real.arctan (b/Real.sqrt (1+energy n)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two (b/Real.sqrt (1+energy n))).le
      (by positivity : 0 ≤ 2/Real.pi)
    convert h using 1
    field_simp [Real.pi_ne_zero]
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul hB (blockTransform_norm 𝕜 n (x n)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem cutoff_strong (x : OscillatorSpace 𝕜) :
    Tendsto (fun b : ℝ => BottResolvent.cutoff (rFamily 𝕜) b x) atTop (𝓝 (boundedTransform 𝕜 x)) := by
  let z (b : ℝ) := BottResolvent.cutoff (rFamily 𝕜) b x - boundedTransform 𝕜 x
  have hs : Summable (fun n : Level => 4 * ‖x n‖^2) := by
    have h := x.property.summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h.mul_left 4
  have hlim : Tendsto (fun b : ℝ => ∑' n : Level, ‖z b n‖^2) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕:=atTop) (f:=fun b n => ‖z b n‖^2)
      (g:=fun _ : Level => (0:ℝ)) hs ?_ ?_
    · simpa using h
    · intro n
      have he := ((cutoff_coord_tendsto 𝕜 x n).sub (tendsto_const_nhds (x:=boundedTransform 𝕜 x n))).norm.pow 2
      simpa [z] using he
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
      intro n
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hnorm : ‖z b n‖ ≤ 2*‖x n‖ := by
        change ‖BottResolvent.cutoff (rFamily 𝕜) b x n - boundedTransform 𝕜 x n‖ ≤ _
        rw [boundedTransform_apply]
        exact (norm_sub_le _ _).trans (by linarith [cutoff_coord_bound 𝕜 b hb x n,blockTransform_norm 𝕜 n (x n)])
      nlinarith [norm_nonneg (z b n),sq_nonneg (2*‖x n‖-‖z b n‖)]
  have hsq (b : ℝ) : ‖z b‖^2 = ∑' n : Level, ‖z b n‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (z b)
  have hn := hlim.congr (fun b => (hsq b).symm)
  have hroot := (Real.continuous_sqrt.tendsto 0).comp hn
  have hz : Tendsto z atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hroot)
  exact tendsto_sub_nhds_zero_iff.mp hz

def transportCLM : (OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜) →L[𝕜]
    (ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜) :=
  ({toFun := transport 𝕜
    map_add' S T := by
      ext1 x; apply (actualEquiv 𝕜).injective
      simp only [add_apply,map_add,actualEquiv_transport]
    map_smul' c T := by
      ext1 x; apply (actualEquiv 𝕜).injective
      simp only [smul_apply,map_smul,actualEquiv_transport,RingHom.id_apply]} :
      (OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜) →ₗ[𝕜]
      (ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜)).mkContinuous 1
      (fun T => (transport_norm 𝕜 T).trans_eq (one_mul _).symm)

def actualQFamily (t : ℝ) := actualQ 𝕜 (lam t) (lam_pos t)
def actualRFamily (t : ℝ) := actualR 𝕜 (lam t) (lam_pos t)

theorem continuous_actualQFamily : Continuous (actualQFamily 𝕜) :=
  (transportCLM 𝕜).continuous.comp (continuous_qFamily 𝕜)

theorem continuous_actualRFamily : Continuous (actualRFamily 𝕜) :=
  (transportCLM 𝕜).continuous.comp (continuous_rFamily 𝕜)

theorem cutoff_actual_eq (b : ℝ) :
    BottResolvent.cutoff (actualRFamily 𝕜) b = transport 𝕜 (BottResolvent.cutoff (rFamily 𝕜) b) := by
  ext1 x
  apply (actualEquiv 𝕜).injective
  rw [actualEquiv_transport,BottResolvent.cutoff_apply _ (continuous_actualRFamily 𝕜),
    BottResolvent.cutoff_apply _ (continuous_rFamily 𝕜),map_smul]
  congr 1
  let E := (actualEquiv 𝕜).toContinuousLinearEquiv.toContinuousLinearMap
  have he := E.intervalIntegral_comp_comm ((continuous_actualRFamily 𝕜).clm_apply (continuous_const : Continuous fun _ : ℝ => x) |>.intervalIntegrable (μ:=volume) 0 b)
  change E (∫ t in 0..b,actualRFamily 𝕜 t x) = _
  refine he.symm.trans ?_
  apply intervalIntegral.integral_congr
  intro t _
  exact actualEquiv_transport 𝕜 _ x

theorem cutoff_strong_actual (x : ActualSpace 𝕜) :
    Tendsto (fun b : ℝ => BottResolvent.cutoff (actualRFamily 𝕜) b x) atTop (𝓝 (actualTransform 𝕜 x)) := by
  have he := ((actualEquiv 𝕜).symm.continuous.tendsto _).comp (cutoff_strong 𝕜 (actualEquiv 𝕜 x))
  simpa only [Function.comp_def,cutoff_actual_eq,transport,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,actualTransform] using he

end Bost.KK.BottOscillator
