module

public import Bost.Amenable.HigsonKasparovRealWeightTransform

@[expose] public noncomputable section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace lp

namespace Bost.Amenable.HigsonKasparov

variable (w : ℕ → ℝ)

def realWeightPhaseBlock (ν : Excitation) : SpinOps ν.support.card :=
  (Real.sqrt (realWeightEnergy w ν))⁻¹ • realWeightBlock w ν

theorem norm_realWeightPhaseBlock_le (ν : Excitation) : ‖realWeightPhaseBlock w ν‖ ≤ 1 := by
  let a := Real.sqrt (realWeightEnergy w ν)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  change ‖a⁻¹ • realWeightBlock w ν‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ha)]
  exact (mul_le_mul_of_nonneg_left (realWeightBlock_norm_le w ν) (inv_nonneg.mpr ha)).trans
    (inv_mul_le_one (a:=a))

theorem realWeightPhaseBlock_star (ν : Excitation) :
    star (realWeightPhaseBlock w ν)=realWeightPhaseBlock w ν := by
  let r := (Real.sqrt (realWeightEnergy w ν))⁻¹
  change star (r • realWeightBlock w ν)=r • realWeightBlock w ν
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) r (realWeightBlock w ν),star_smul,
    realWeightBlock_star]
  exact congrArg (fun a : ℂ => a • realWeightBlock w ν) (Complex.conj_ofReal r)

theorem realWeightPhaseBlock_zero : realWeightPhaseBlock w (0 : Excitation)=0 := by
  have he : realWeightEnergy w 0=0 := by simp [realWeightEnergy]
  rw [realWeightPhaseBlock,he,Real.sqrt_zero,inv_zero]
  exact zero_smul ℝ (realWeightBlock w (0 : Excitation))

theorem realWeightPhaseBlock_square_apply (hw : ∀ i, w i ≠ 0) (ν : Excitation)
    (x : ExcitationSpin ν) :
    realWeightPhaseBlock w ν (realWeightPhaseBlock w ν x)=if ν=0 then 0 else x := by
  by_cases hν : ν=0
  · subst ν
    rw [ite_eq_left rfl,realWeightPhaseBlock_zero,zero_apply]
  · rw [ite_eq_right hν]
    let e := realWeightEnergy w ν
    let r := (Real.sqrt e)⁻¹
    let B := realWeightBlock w ν
    change r • B (r • B x)=x
    have hB : B (B x)=e • x :=
      congrArg (fun T : SpinOps ν.support.card => T x) (realWeightBlock_sq w ν)
    have he : 0 < e := realWeightEnergy_pos w hw hν
    have hr : (r*r)*e=1 := by
      change ((Real.sqrt e)⁻¹*(Real.sqrt e)⁻¹)*e=1
      rw [← pow_two,inv_pow,Real.sq_sqrt he.le,inv_mul_cancel₀ he.ne']
    rw [map_smul_of_tower,hB,smul_smul,smul_smul,hr,one_smul]

def realWeightPhase : ExcitationHilbert →L[ℂ] ExcitationHilbert :=
  HilbertSum.fromBlocks (realWeightPhaseBlock w) 1 zero_le_one (norm_realWeightPhaseBlock_le w)

theorem realWeightPhase_selfAdjoint : IsSelfAdjoint (realWeightPhase w) := by
  change star (realWeightPhase w)=realWeightPhase w
  rw [star_eq_adjoint,eq_comm,eq_adjoint_iff]
  apply HilbertSum.fromBlocks_symmetric
  intro ν x y
  rw [← adjoint_inner_right,← star_eq_adjoint,realWeightPhaseBlock_star]

theorem realWeightPhase_vacuum : realWeightPhase w oscillatorVacuum=0 := by
  apply lp.ext
  funext ν
  change realWeightPhaseBlock w ν (oscillatorVacuum ν)=0
  by_cases hν : ν=0
  · subst ν
    rw [realWeightPhaseBlock_zero,zero_apply]
  · rw [oscillatorVacuum,lp.single_apply_ne _ _ _ hν,map_zero]

theorem oscillatorVacuum_inner (x : ExcitationHilbert) :
    ⟪oscillatorVacuum,x⟫_ℂ=⟪vacuum ((0 : Excitation).support.card),x 0⟫_ℂ := by
  rw [lp.inner_eq_tsum,tsum_eq_single 0]
  · rw [oscillatorVacuum,lp.single_apply_self]
  · intro ν hν
    rw [oscillatorVacuum,lp.single_apply_ne _ _ _ hν,inner_zero_left]

theorem zeroExcitation_vacuum_inner (x : ExcitationSpin 0) :
    ⟪vacuum ((0 : Excitation).support.card),x⟫_ℂ • vacuum ((0 : Excitation).support.card)=x := by
  obtain ⟨c,hc⟩ : ∃ c : ℂ, x=c • vacuum ((0 : Excitation).support.card) := ⟨x ∅,Fock_zero_repr x⟩
  rw [hc,inner_smul_right,inner_self_eq_norm_sq_to_K,norm_vacuum]
  norm_num

theorem realWeightPhase_square (hw : ∀ i, w i ≠ 0) :
    realWeightPhase w*realWeightPhase w =
      1-InnerProductSpace.rankOne ℂ oscillatorVacuum oscillatorVacuum := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext ν
  change realWeightPhaseBlock w ν (realWeightPhaseBlock w ν (x ν)) =
    x ν - ⟪oscillatorVacuum,x⟫_ℂ • oscillatorVacuum ν
  rw [realWeightPhaseBlock_square_apply w hw]
  by_cases hν : ν=0
  · subst ν
    rw [ite_eq_left rfl,oscillatorVacuum_inner,oscillatorVacuum,lp.single_apply_self,
      zeroExcitation_vacuum_inner,sub_self]
  · rw [ite_eq_right hν,oscillatorVacuum,lp.single_apply_ne _ _ _ hν,smul_zero,sub_zero]

theorem realWeightPhaseDifference_tail (hw : ∀ i, w i ≠ 0) (ν : Excitation) (hν : ν ≠ 0) :
    ‖realWeightPhaseBlock w ν-realWeightBoundedBlock w ν‖ ≤ (1+realWeightEnergy w ν)⁻¹ := by
  let e := realWeightEnergy w ν
  let a := Real.sqrt e
  let b := Real.sqrt (1+e)
  have he : 0 < e := realWeightEnergy_pos w hw hν
  have ha : 0 < a := Real.sqrt_pos.mpr he
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hasq : a^2=e := Real.sq_sqrt he.le
  have hbsq : b^2=1+e := Real.sq_sqrt (by positivity)
  have hscalar : (a⁻¹-b⁻¹)*a ≤ (1+e)⁻¹ := by
    rw [sub_mul,inv_mul_cancel₀ ha.ne',inv_mul_eq_div,← hbsq,inv_eq_one_div,
      le_div_iff₀ (by positivity)]
    have h₀ : a*a ≤ b*a := mul_le_mul_of_nonneg_right hab ha.le
    have h₁ : (1-a/b)*b^2=b^2-a*b := by field_simp
    rw [h₁]
    nlinarith
  change ‖a⁻¹ • realWeightBlock w ν-b⁻¹ • realWeightBlock w ν‖ ≤ _
  have hr : 0 ≤ a⁻¹-b⁻¹ := sub_nonneg.mpr ((inv_le_inv₀ hb ha).2 hab)
  rw [(sub_smul a⁻¹ b⁻¹ (realWeightBlock w ν)).symm,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left (realWeightBlock_norm_le w ν) hr).trans hscalar

theorem realWeightPhaseDifference_compact (hw : ∀ i, 1 ≤ (w i)^2)
    (hp : ∀ R : ℝ, {i : ℕ | (w i)^2 ≤ R}.Finite) :
    IsCompactOperator (realWeightPhase w-realWeightTransform w) := by
  let D (ν : Excitation) := realWeightPhaseBlock w ν-realWeightBoundedBlock w ν
  have hD (ν : Excitation) : ‖D ν‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (norm_realWeightPhaseBlock_le w ν)
      (norm_realWeightBoundedBlock_le w ν)).trans_eq (by norm_num))
  have hrep : realWeightPhase w-realWeightTransform w=HilbertSum.fromBlocks D 2 (by norm_num) hD := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext ν
    rfl
  have hpos (i : ℕ) : w i ≠ 0 := fun hi => by have h := hw i; rw [hi] at h; norm_num at h
  rw [hrep]
  apply HilbertSum.fromBlocks_compact
  have he : Tendsto (realWeightEnergy w) cofinite atTop := by
    apply tendsto_atTop.mpr
    intro R
    exact eventually_cofinite.mpr ((finite_realWeightEnergy_sublevel w hw hp R).subset
      (fun ν hν => (lt_of_not_ge hν).le))
  have hi := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun ν => le_add_of_nonneg_left (zero_le_one' ℝ)) he)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hi
  filter_upwards [eventually_cofinite_ne (0 : Excitation)] with ν hν
  exact realWeightPhaseDifference_tail w hpos ν hν

end Bost.Amenable.HigsonKasparov
