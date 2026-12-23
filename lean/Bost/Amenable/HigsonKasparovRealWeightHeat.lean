module

public import Bost.Amenable.HigsonKasparovRealWeightPhase
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace lp

namespace Bost.Amenable.HigsonKasparov

variable (w : ℕ → ℝ)

theorem realWeightEnergy_tendsto (hw : ∀ i, 1 ≤ (w i)^2)
    (hp : ∀ R : ℝ, {i : ℕ | (w i)^2 ≤ R}.Finite) :
    Tendsto (realWeightEnergy w) cofinite atTop := by
  apply tendsto_atTop.mpr
  intro R
  exact eventually_cofinite.mpr ((finite_realWeightEnergy_sublevel w hw hp R).subset
    (fun ν hν => (lt_of_not_ge hν).le))

def realWeightHeatCoefficient (t : ℝ) (ν : Excitation) : ℝ := Real.exp (-t*realWeightEnergy w ν)

def realWeightHeatBlock (t : ℝ) (ν : Excitation) : SpinOps ν.support.card :=
  realWeightHeatCoefficient w t ν • 1

theorem norm_realWeightHeatBlock_le (t : ℝ) (ν : Excitation) :
    ‖realWeightHeatBlock w t ν‖ ≤ realWeightHeatCoefficient w t ν := by
  rw [realWeightHeatBlock,norm_smul,Real.norm_eq_abs,realWeightHeatCoefficient,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le

theorem realWeightHeatCoefficient_le_one (t : ℝ) (ht : 0≤t) (ν : Excitation) :
    realWeightHeatCoefficient w t ν≤1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (realWeightEnergy_nonneg w ν))

def realWeightHeat (t : ℝ) (ht : 0≤t) : ExcitationHilbert →L[ℂ] ExcitationHilbert :=
  HilbertSum.fromBlocks (realWeightHeatBlock w t) 1 zero_le_one fun ν =>
    (norm_realWeightHeatBlock_le w t ν).trans (realWeightHeatCoefficient_le_one w t ht ν)

theorem realWeightHeat_apply (t : ℝ) (ht : 0≤t) (x : ExcitationHilbert) (ν : Excitation) :
    realWeightHeat w t ht x ν = realWeightHeatCoefficient w t ν • x ν := rfl

theorem realWeightHeatCoefficient_tendsto (t : ℝ) (ht : 0<t) (hw : ∀ i, 1 ≤ (w i)^2)
    (hp : ∀ R : ℝ, {i : ℕ | (w i)^2 ≤ R}.Finite) :
    Tendsto (realWeightHeatCoefficient w t) cofinite (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos ht)).mpr
    (realWeightEnergy_tendsto w hw hp))

theorem realWeightHeat_compact (t : ℝ) (ht : 0<t) (hw : ∀ i, 1 ≤ (w i)^2)
    (hp : ∀ R : ℝ, {i : ℕ | (w i)^2 ≤ R}.Finite) : IsCompactOperator (realWeightHeat w t ht.le) := by
  apply HilbertSum.fromBlocks_compact
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_realWeightHeatBlock_le w t)
    (realWeightHeatCoefficient_tendsto w t ht hw hp)

theorem realWeightHeat_semigroup (s t : ℝ) (hs : 0≤s) (ht : 0≤t) :
    realWeightHeat w s hs*realWeightHeat w t ht=realWeightHeat w (s+t) (add_nonneg hs ht) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext ν
  rw [mul_apply_eq_comp,realWeightHeat_apply,realWeightHeat_apply,realWeightHeat_apply,smul_smul]
  unfold realWeightHeatCoefficient
  rw [← Real.exp_add,show -s*realWeightEnergy w ν + -t*realWeightEnergy w ν =
    -(s+t)*realWeightEnergy w ν from by ring]

def realWeightTimesHeatBlock (t : ℝ) (ν : Excitation) : SpinOps ν.support.card :=
  realWeightHeatCoefficient w t ν • realWeightBlock w ν

theorem norm_realWeightTimesHeatBlock_le (t : ℝ) (ht : 0<t) (ν : Excitation) :
    ‖realWeightTimesHeatBlock w t ν‖ ≤ (Real.sqrt t)⁻¹*realWeightHeatCoefficient w (t/2) ν := by
  let e := realWeightEnergy w ν
  have he : 0≤e := realWeightEnergy_nonneg _ _
  have hsqrt : Real.sqrt e*Real.exp (-(t/2)*e)≤(Real.sqrt t)⁻¹ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt he,← Real.exp_nat_mul,inv_pow,Real.sq_sqrt ht.le]
    rw [← one_div,le_div_iff₀ ht]
    calc
      _ = (t*e)*Real.exp (-(t*e)) := by
        rw [show ((2:ℕ):ℝ)*(-(t/2)*e)=-(t*e) by push_cast; ring]
        ring
      _ ≤ Real.exp (t*e)*Real.exp (-(t*e)) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (t*e)]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [realWeightTimesHeatBlock,norm_smul,Real.norm_eq_abs,realWeightHeatCoefficient,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (realWeightBlock_norm_le w ν) (Real.exp_pos _).le).trans ?_
  change Real.exp (-t*e)*Real.sqrt e≤(Real.sqrt t)⁻¹*Real.exp (-(t/2)*e)
  have h : Real.exp (-t*e)=Real.exp (-(t/2)*e)*Real.exp (-(t/2)*e) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h]
  calc
    _ = (Real.sqrt e*Real.exp (-(t/2)*e))*Real.exp (-(t/2)*e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le

def realWeightTimesHeat (t : ℝ) (ht : 0<t) : ExcitationHilbert →L[ℂ] ExcitationHilbert :=
  HilbertSum.fromBlocks (realWeightTimesHeatBlock w t) (Real.sqrt t)⁻¹ (by positivity) fun ν =>
    (norm_realWeightTimesHeatBlock_le w t ht ν).trans (mul_le_of_le_one_right (by positivity)
      (realWeightHeatCoefficient_le_one w (t/2) (by positivity) ν))

theorem realWeightTimesHeat_compact (t : ℝ) (ht : 0<t) (hw : ∀ i, 1 ≤ (w i)^2)
    (hp : ∀ R : ℝ, {i : ℕ | (w i)^2 ≤ R}.Finite) : IsCompactOperator (realWeightTimesHeat w t ht) := by
  apply HilbertSum.fromBlocks_compact
  have h := (realWeightHeatCoefficient_tendsto w (t/2) (by positivity) hw hp).const_mul (Real.sqrt t)⁻¹
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_realWeightTimesHeatBlock_le w t ht)
    (by simpa only [mul_zero] using h)

end Bost.Amenable.HigsonKasparov
