module

public import Bost.KK.BottOscillatorLift

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace
open ContinuousLinearMap

namespace Bost.KK.BottOscillator

open BottClifford

variable (𝕜 : Type) [RCLike 𝕜]

theorem blockOperator_norm (n : Level) (x : Block 𝕜 n) : ‖blockOperator 𝕜 n x‖ = Real.sqrt (energy n) * ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [blockOperator_norm_sq,mul_pow,Real.sq_sqrt (energy_nonneg n)]

def blockTransform (n : Level) : Block 𝕜 n →L[𝕜] Block 𝕜 n :=
  ((Real.sqrt (1+energy n):ℝ):𝕜)⁻¹ • blockOperator 𝕜 n

theorem blockTransform_norm (n : Level) (x : Block 𝕜 n) : ‖blockTransform 𝕜 n x‖ ≤ ‖x‖ := by
  have hp : 0 < 1+energy n := by linarith [energy_nonneg n]
  change ‖((Real.sqrt (1+energy n):ℝ):𝕜)⁻¹ • blockOperator 𝕜 n x‖ ≤ _
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,inv_pow,Real.sq_sqrt hp.le,blockOperator_norm_sq]
  rw [inv_mul_eq_div,div_le_iff₀ hp]
  nlinarith [sq_nonneg ‖x‖]

theorem blockTransform_square (n : Level) (x : Block 𝕜 n) :
    blockTransform 𝕜 n (blockTransform 𝕜 n x) = ((energy n/(1+energy n):ℝ):𝕜) • x := by
  have h : 0 < 1+energy n := by linarith [energy_nonneg n]
  change ((Real.sqrt (1+energy n):ℝ):𝕜)⁻¹ • blockOperator 𝕜 n (((Real.sqrt (1+energy n):ℝ):𝕜)⁻¹ • blockOperator 𝕜 n x) = _
  rw [map_smul,blockOperator_square,smul_smul,smul_smul]
  congr 1
  have hr : (Real.sqrt (1+energy n))⁻¹*(Real.sqrt (1+energy n))⁻¹*energy n = energy n/(1+energy n) := by
    rw [← pow_two,inv_pow,Real.sq_sqrt h.le]
    field_simp
  exact_mod_cast hr

theorem blockTransform_selfAdjoint (n : Level) (x y : Block 𝕜 n) :
    ⟪blockTransform 𝕜 n x,y⟫_𝕜 = ⟪x,blockTransform 𝕜 n y⟫_𝕜 := by
  change ⟪((Real.sqrt (1+energy n):ℝ):𝕜)⁻¹ • blockOperator 𝕜 n x,y⟫_𝕜 =
    ⟪x,((Real.sqrt (1+energy n):ℝ):𝕜)⁻¹ • blockOperator 𝕜 n y⟫_𝕜
  let r : 𝕜 := ((Real.sqrt (1+energy n):ℝ):𝕜)⁻¹
  have hL := inner_smul_left (blockOperator 𝕜 n x) y r
  have hR := inner_smul_right x (blockOperator 𝕜 n y) r
  change ⟪r • blockOperator 𝕜 n x,y⟫_𝕜 = ⟪x,r • blockOperator 𝕜 n y⟫_𝕜
  rw [hL,hR,blockOperator_selfAdjoint]
  have hr : star r = r := by simp [r,RCLike.star_def]
  change star r * _ = _
  rw [hr]

def boundedTransform : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜 :=
  blockLift 𝕜 (blockTransform 𝕜) 1 zero_le_one (fun n x => by rw [one_mul]; exact blockTransform_norm 𝕜 n x)

@[simp] theorem boundedTransform_apply (x : OscillatorSpace 𝕜) (n : Level) :
    boundedTransform 𝕜 x n = blockTransform 𝕜 n (x n) := rfl

theorem boundedTransform_norm : ‖boundedTransform 𝕜‖ ≤ 1 := blockLift_norm 𝕜 _ _ _ _

theorem boundedTransform_selfAdjoint (x y : OscillatorSpace 𝕜) :
    ⟪boundedTransform 𝕜 x,y⟫_𝕜 = ⟪x,boundedTransform 𝕜 y⟫_𝕜 := blockLift_selfAdjoint 𝕜 _ _ _ _ (blockTransform_selfAdjoint 𝕜) x y

def grading : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜 :=
  blockLift 𝕜 (blockParity 𝕜) 1 zero_le_one (fun n x => by rw [one_mul,blockParity_norm])

@[simp] theorem grading_apply (x : OscillatorSpace 𝕜) (n : Level) : grading 𝕜 x n = blockParity 𝕜 n (x n) := rfl

theorem grading_square : grading 𝕜 * grading 𝕜 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext n
  exact blockParity_square 𝕜 n (x n)

theorem grading_selfAdjoint (x y : OscillatorSpace 𝕜) :
    ⟪grading 𝕜 x,y⟫_𝕜 = ⟪x,grading 𝕜 y⟫_𝕜 := blockLift_selfAdjoint 𝕜 _ _ _ _ (blockParity_selfAdjoint 𝕜) x y

theorem boundedTransform_odd : grading 𝕜 * boundedTransform 𝕜 = -(boundedTransform 𝕜 * grading 𝕜) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext n
  change blockParity 𝕜 n (blockTransform 𝕜 n (x n)) = -blockTransform 𝕜 n (blockParity 𝕜 n (x n))
  change blockParity 𝕜 n (((Real.sqrt (1+energy n):ℝ):𝕜)⁻¹ • blockOperator 𝕜 n (x n)) = _
  rw [map_smul,blockParity_odd,smul_neg]
  rfl

def blockQ (a : ℝ) (n : Level) : Block 𝕜 n →L[𝕜] Block 𝕜 n := ((a^2+energy n)⁻¹ : ℝ) • (1 : Block 𝕜 n →L[𝕜] Block 𝕜 n)

def blockR (a : ℝ) (n : Level) : Block 𝕜 n →L[𝕜] Block 𝕜 n := ((a^2+energy n)⁻¹ : ℝ) • blockOperator 𝕜 n

theorem blockQ_norm (a : ℝ) (ha : 0 < a) (n : Level) (x : Block 𝕜 n) : ‖blockQ 𝕜 a n x‖ ≤ (a^2)⁻¹ * ‖x‖ := by
  have hd : 0 < a^2+energy n := by linarith [energy_nonneg n,sq_pos_of_pos ha]
  change ‖(a^2+energy n)⁻¹ • x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hd.le)]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hd (sq_pos_of_pos ha)).2 (by linarith [energy_nonneg n])) (norm_nonneg _)

theorem blockR_norm (a : ℝ) (ha : 0 < a) (n : Level) (x : Block 𝕜 n) : ‖blockR 𝕜 a n x‖ ≤ a⁻¹ * ‖x‖ := by
  have hd : 0 < a^2+energy n := by linarith [energy_nonneg n, sq_pos_of_pos ha]
  change ‖(a^2+energy n)⁻¹ • blockOperator 𝕜 n x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hd.le),blockOperator_norm,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [inv_mul_eq_div,div_le_iff₀ hd,inv_mul_eq_div,le_div_iff₀ ha]
  have h := Real.sq_sqrt (energy_nonneg n)
  nlinarith [sq_nonneg (a-Real.sqrt (energy n))]

def Q (a : ℝ) (ha : 0 < a) : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜 :=
  blockLift 𝕜 (blockQ 𝕜 a) (a^2)⁻¹ (by positivity) (blockQ_norm 𝕜 a ha)

def R (a : ℝ) (ha : 0 < a) : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜 :=
  blockLift 𝕜 (blockR 𝕜 a) a⁻¹ (by positivity) (blockR_norm 𝕜 a ha)

@[simp] theorem Q_apply (a : ℝ) (ha : 0 < a) (x : OscillatorSpace 𝕜) (n : Level) :
    Q 𝕜 a ha x n = (a^2+energy n)⁻¹ • x n := rfl

@[simp] theorem R_apply (a : ℝ) (ha : 0 < a) (x : OscillatorSpace 𝕜) (n : Level) :
    R 𝕜 a ha x n = (a^2+energy n)⁻¹ • blockOperator 𝕜 n (x n) := rfl

theorem Q_norm (a : ℝ) (ha : 0 < a) : ‖Q 𝕜 a ha‖ ≤ (a^2)⁻¹ := blockLift_norm 𝕜 _ _ _ _

theorem R_norm (a : ℝ) (ha : 0 < a) : ‖R 𝕜 a ha‖ ≤ a⁻¹ := blockLift_norm 𝕜 _ _ _ _

theorem Q_compact (a : ℝ) (ha : 0 < a) : IsCompactOperator (Q 𝕜 a ha) := by
  apply blockLift_compact
  intro ε hε
  let S := (energy_finite (ε⁻¹)).toFinset
  refine ⟨S,fun n hn x => ?_⟩
  have hE : ε⁻¹ < energy n := lt_of_not_ge (fun h => hn ((Set.Finite.mem_toFinset _).2 h))
  have hd : 0 < a^2+energy n := by linarith [energy_nonneg n,sq_pos_of_pos ha]
  change ‖(a^2+energy n)⁻¹ • x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hd.le)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [inv_le_comm₀ hd hε]
  linarith [sq_nonneg a]

theorem R_compact (a : ℝ) (ha : 0 < a) : IsCompactOperator (R 𝕜 a ha) := by
  apply blockLift_compact
  intro ε hε
  let S := (energy_finite ((ε⁻¹)^2)).toFinset
  refine ⟨S,fun n hn x => ?_⟩
  have hE : (ε⁻¹)^2 < energy n := lt_of_not_ge (fun h => hn ((Set.Finite.mem_toFinset _).2 h))
  have hs : ε⁻¹ < Real.sqrt (energy n) := by
    apply (sq_lt_sq₀ (inv_nonneg.mpr hε.le) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (energy_nonneg n)]
  have hs0 : 0 < Real.sqrt (energy n) := (inv_pos.mpr hε).trans hs
  have hd : 0 < a^2+energy n := by linarith [energy_nonneg n,sq_pos_of_pos ha]
  change ‖(a^2+energy n)⁻¹ • blockOperator 𝕜 n x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hd.le),blockOperator_norm,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (Real.sqrt (energy n))⁻¹ := by
      rw [inv_mul_eq_div,div_le_iff₀ hd,inv_mul_eq_div,le_div_iff₀ hs0]
      nlinarith [Real.sq_sqrt (energy_nonneg n),sq_nonneg a]
    _ ≤ ε := by rw [inv_le_comm₀ hs0 hε]; exact hs.le

theorem boundedTransform_defect : 1 - boundedTransform 𝕜 * boundedTransform 𝕜 = Q 𝕜 1 zero_lt_one := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext n
  change x n-blockTransform 𝕜 n (blockTransform 𝕜 n (x n)) = _
  rw [blockTransform_square,Q_apply]
  have hd : 0 < 1+energy n := by linarith [energy_nonneg n]
  have he : (1:𝕜)-((energy n/(1+energy n):ℝ):𝕜)=(((1+energy n)⁻¹:ℝ):𝕜) := by
    exact_mod_cast (show 1-energy n/(1+energy n)=(1+energy n)⁻¹ by field_simp; ring)
  let v : Block 𝕜 n := x n
  change v - ((energy n/(1+energy n):ℝ):𝕜) • v = (1^2+energy n)⁻¹ • v
  calc
    _ = ((1:𝕜)-((energy n/(1+energy n):ℝ):𝕜)) • v := by rw [sub_smul,one_smul]
    _ = _ := by
      rw [he,one_pow]
      exact (RCLike.real_smul_eq_coe_smul (K:=𝕜) ((1+energy n)⁻¹) v).symm

theorem boundedTransform_defect_compact : IsCompactOperator ((1 : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜) - boundedTransform 𝕜 * boundedTransform 𝕜) := by
  rw [boundedTransform_defect]
  exact Q_compact 𝕜 1 zero_lt_one

end Bost.KK.BottOscillator
