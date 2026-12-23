module

public import Bost.KK.BottOscillatorKernel

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap

namespace Bost.KK.BottOscillator

variable (𝕜 : Type) [RCLike 𝕜]

def blockPhase (n : Level) : Block 𝕜 n →L[𝕜] Block 𝕜 n :=
  ((Real.sqrt (energy n):ℝ):𝕜)⁻¹ • blockOperator 𝕜 n

theorem blockPhase_norm (n : Level) (x : Block 𝕜 n) : ‖blockPhase 𝕜 n x‖ ≤ ‖x‖ := by
  rw [blockPhase,smul_apply,norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),blockOperator_norm]
  by_cases hn : energy n = 0
  · rw [hn,Real.sqrt_zero,inv_zero,zero_mul]; positivity
  · have hp := Real.sqrt_pos.mpr (lt_of_le_of_ne (energy_nonneg n) (Ne.symm hn))
    rw [← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

theorem blockPhase_square (n : Level) (x : Block 𝕜 n) :
    blockPhase 𝕜 n (blockPhase 𝕜 n x) = if n=0 then 0 else x := by
  by_cases hn : n=0
  · subst n
    simp [blockPhase,energy]
  · have hE := lt_of_le_of_ne (energy_nonneg n) (Ne.symm ((energy_eq_zero n).not.mpr hn))
    rw [ite_eq_right hn]
    change ((Real.sqrt (energy n):ℝ):𝕜)⁻¹ • blockOperator 𝕜 n
      (((Real.sqrt (energy n):ℝ):𝕜)⁻¹ • blockOperator 𝕜 n x) = x
    rw [map_smul,blockOperator_square,smul_smul,smul_smul]
    have he : ((Real.sqrt (energy n))⁻¹ * (Real.sqrt (energy n))⁻¹) * energy n = 1 := by
      rw [← pow_two,inv_pow,Real.sq_sqrt hE.le,inv_mul_cancel₀ hE.ne']
    have hc : ((Real.sqrt (energy n):ℝ):𝕜)⁻¹ * ((Real.sqrt (energy n):ℝ):𝕜)⁻¹ * (energy n :𝕜) = 1 := by exact_mod_cast he
    rw [hc,one_smul]

theorem blockPhase_selfAdjoint (n : Level) (x y : Block 𝕜 n) :
    inner 𝕜 (blockPhase 𝕜 n x) y = inner 𝕜 x (blockPhase 𝕜 n y) := by
  change inner 𝕜 (((Real.sqrt (energy n):ℝ):𝕜)⁻¹ • blockOperator 𝕜 n x) y =
    inner 𝕜 x (((Real.sqrt (energy n):ℝ):𝕜)⁻¹ • blockOperator 𝕜 n y)
  let r : 𝕜 := ((Real.sqrt (energy n):ℝ):𝕜)⁻¹
  have hL := inner_smul_left (blockOperator 𝕜 n x) y r
  have hR := inner_smul_right x (blockOperator 𝕜 n y) r
  change inner 𝕜 (r • blockOperator 𝕜 n x) y = inner 𝕜 x (r • blockOperator 𝕜 n y)
  rw [hL,hR,blockOperator_selfAdjoint]
  have hr : star r = r := by simp [r,RCLike.star_def]
  change star r * _ = _
  rw [hr]

def phaseTransform : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜 :=
  blockLift 𝕜 (blockPhase 𝕜) 1 zero_le_one (fun n x => by rw [one_mul]; exact blockPhase_norm 𝕜 n x)

theorem phaseTransform_selfAdjoint (x y : OscillatorSpace 𝕜) :
    inner 𝕜 (phaseTransform 𝕜 x) y = inner 𝕜 x (phaseTransform 𝕜 y) :=
  blockLift_selfAdjoint 𝕜 _ _ _ _ (blockPhase_selfAdjoint 𝕜) x y

theorem phaseTransform_odd : grading 𝕜 * phaseTransform 𝕜 = -(phaseTransform 𝕜 * grading 𝕜) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext n
  change blockParity 𝕜 n (blockPhase 𝕜 n (x n)) = -blockPhase 𝕜 n (blockParity 𝕜 n (x n))
  rw [blockPhase,smul_apply,smul_apply,map_smul,blockParity_odd,smul_neg]

theorem phaseTransform_vacuum : phaseTransform 𝕜 (vacuum 𝕜) = 0 := by
  apply lp.ext
  funext n
  change blockPhase 𝕜 n (vacuum 𝕜 n) = 0
  by_cases hn : n=0
  · subst n
    simp [blockPhase,energy]
  · rw [vacuum,lp.single_apply_ne _ _ _ hn,map_zero]

theorem vacuum_inner (x : OscillatorSpace 𝕜) : inner 𝕜 (vacuum 𝕜) x = inner 𝕜 (vacuumBlock 𝕜) (x 0) := by
  rw [lp.inner_eq_tsum,tsum_eq_single 0]
  · rw [vacuum,lp.single_apply_self]
  · intro n hn
    rw [vacuum,lp.single_apply_ne _ _ _ hn,inner_zero_left]

theorem vacuumBlock_inner (x : Block 𝕜 0) : inner 𝕜 (vacuumBlock 𝕜) x • vacuumBlock 𝕜 = x := by
  obtain ⟨c,rfl⟩ := vacuumBlock_spans 𝕜 x
  have he := inner_smul_right (𝕜:=𝕜) (vacuumBlock 𝕜) (vacuumBlock 𝕜) c
  rw [he,inner_self_eq_norm_sq_to_K,vacuumBlock_norm]
  simp

theorem phaseTransform_square : phaseTransform 𝕜 * phaseTransform 𝕜 =
    1-InnerProductSpace.rankOne 𝕜 (vacuum 𝕜) (vacuum 𝕜) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext n
  change blockPhase 𝕜 n (blockPhase 𝕜 n (x n)) =
    x n - inner 𝕜 (vacuum 𝕜) x • vacuum 𝕜 n
  by_cases hn : n=0
  · subst n
    rw [blockPhase_square,ite_eq_left rfl,vacuum_inner,vacuum,lp.single_apply_self,vacuumBlock_inner,sub_self]
  · rw [blockPhase_square,ite_eq_right hn,vacuum,lp.single_apply_ne _ _ _ hn,smul_zero,sub_zero]

def differenceBlock (n : Level) : Block 𝕜 n →L[𝕜] Block 𝕜 n :=
  blockPhase 𝕜 n - blockTransform 𝕜 n

theorem differenceBlock_norm (n : Level) (x : Block 𝕜 n) : ‖differenceBlock 𝕜 n x‖ ≤ 2 * ‖x‖ := by
  change ‖blockPhase 𝕜 n x - blockTransform 𝕜 n x‖ ≤ _
  exact (norm_sub_le _ _).trans ((add_le_add (blockPhase_norm 𝕜 n x) (blockTransform_norm 𝕜 n x)).trans_eq (by ring))

theorem phaseDifference_tail (n : Level) (hn : n ≠ 0) (x : Block 𝕜 n) :
    ‖differenceBlock 𝕜 n x‖ ≤ (1+energy n)⁻¹ * ‖x‖ := by
  have hE := lt_of_le_of_ne (energy_nonneg n) (Ne.symm ((energy_eq_zero n).not.mpr hn))
  let a := Real.sqrt (energy n)
  let b := Real.sqrt (1+energy n)
  have ha : 0<a := Real.sqrt_pos.mpr hE
  have hb : 0<b := Real.sqrt_pos.mpr (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hasq : a^2=energy n := Real.sq_sqrt hE.le
  have hbsq : b^2=1+energy n := Real.sq_sqrt (by positivity)
  have hscalar : (a⁻¹-b⁻¹)*a ≤ (1+energy n)⁻¹ := by
    rw [sub_mul,inv_mul_cancel₀ ha.ne',inv_mul_eq_div]
    rw [← hbsq]
    rw [inv_eq_one_div,le_div_iff₀ (by positivity)]
    have h₀ : a * a ≤ b*a := mul_le_mul_of_nonneg_right hab ha.le
    have h₁ : (1-a/b)*b^2 = b^2-a*b := by field_simp
    rw [h₁]
    nlinarith
  change ‖(a:𝕜)⁻¹ • blockOperator 𝕜 n x - (b:𝕜)⁻¹ • blockOperator 𝕜 n x‖ ≤ _
  rw [← sub_smul,norm_smul,← RCLike.ofReal_inv,← RCLike.ofReal_inv,← RCLike.ofReal_sub,RCLike.norm_ofReal,abs_of_nonneg (sub_nonneg.mpr ((inv_le_inv₀ hb ha).2 hab)),blockOperator_norm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hscalar (norm_nonneg _)

theorem phaseDifference_compact :
    IsCompactOperator (phaseTransform 𝕜 - boundedTransform 𝕜) := by
  have he : phaseTransform 𝕜 - boundedTransform 𝕜 =
      blockLift 𝕜 (differenceBlock 𝕜) 2 (by norm_num) (differenceBlock_norm 𝕜) := by
    apply ContinuousLinearMap.ext
    intro x; apply lp.ext; funext n; rfl
  rw [he]
  apply blockLift_compact
  intro ε hε
  let S := (energy_finite (ε⁻¹)).toFinset
  refine ⟨S,fun n hn x => ?_⟩
  have hE : ε⁻¹ < energy n := lt_of_not_ge (fun h => hn ((Set.Finite.mem_toFinset _).2 h))
  have hn₀ : n ≠ 0 := by
    intro h
    rw [h,(energy_eq_zero _).2 rfl] at hE
    exact (inv_pos.mpr hε).not_gt hE
  have hh : (1+energy n)⁻¹ ≤ ε := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith [energy_nonneg n]) ]
    have h := hE
    rw [inv_eq_one_div,div_lt_iff₀ hε] at h
    nlinarith
  exact (phaseDifference_tail 𝕜 n hn₀ x).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

end Bost.KK.BottOscillator
