module

public import Bost.KK.Complexify.ModuleMap

public noncomputable section
open Complex ContinuousLinearMap

namespace Bost.KK.Complexify

set_option backward.isDefEq.respectTransparency false

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

variable (re im : E →L[ℝ] V)
  (hre : ∀ (c : ℂ) x, re (c • x)=c.re • re x - c.im • im x)
  (him : ∀ (c : ℂ) x, im (c • x)=c.im • re x + c.re • im x)

def extendLinear (T : V →L[ℝ] W) : E →L[ℂ] W where
  toFun x := T (re x) + I • T (im x)
  map_add' x y := by simp only [map_add,smul_add]; abel
  map_smul' c x := by
    change T (re (c • x)) + I • T (im (c • x))=c • (T (re x) + I • T (im x))
    rw [hre,him,map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
    have hReal (r : ℝ) (w : W) : r • w=(r:ℂ) • w := by
      have h : r • (1:ℂ)=(r:ℂ) := by simp
      simpa only [h,one_smul] using (smul_assoc r (1:ℂ) w).symm
    simp only [hReal,smul_add,smul_smul]
    have h₁ : (c.re:ℂ) + I * (c.im:ℂ)=c := by rw [mul_comm I]; exact Complex.re_add_im c
    have h₂ : -(c.im:ℂ) + I * (c.re:ℂ)=c*I := by apply Complex.ext <;> simp
    rw [← h₁,add_smul]
    rw [h₁,←h₂,add_smul,neg_smul]
    abel
  cont := (T.continuous.comp re.continuous).add ((T.continuous.comp im.continuous).const_smul I)

@[simp] theorem extendLinear_apply (T : V →L[ℝ] W) (x : E) :
    extendLinear re im hre him T x=T (re x)+I • T (im x) := by rfl

private theorem norm_extendLinear (T : V →L[ℝ] W) :
    ‖extendLinear re im hre him T‖ ≤ (‖re‖ + ‖im‖) * ‖T‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  calc
    ‖T (re x)+I • T (im x)‖ ≤ ‖T (re x)‖+‖T (im x)‖ := by
      simpa only [norm_smul,norm_I,one_mul] using norm_add_le (T (re x)) (I • T (im x))
    _ ≤ ‖T‖*‖re x‖+‖T‖*‖im x‖ := add_le_add (T.le_opNorm _) (T.le_opNorm _)
    _ ≤ ‖T‖*(‖re‖*‖x‖)+‖T‖*(‖im‖*‖x‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (re.le_opNorm _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (im.le_opNorm _) (norm_nonneg _))
    _ = ((‖re‖+‖im‖)*‖T‖)*‖x‖ := by ring

def extendLinearCLM : (V →L[ℝ] W) →L[ℝ] (E →L[ℂ] W) :=
  LinearMap.mkContinuous
    { toFun := extendLinear re im hre him
      map_add' T S := ContinuousLinearMap.ext fun x => by
        simp only [extendLinear_apply,add_apply,smul_add]
        abel
      map_smul' r T := ContinuousLinearMap.ext fun x => by
        simp only [extendLinear_apply,smul_apply,smul_add,RingHom.id_apply,smul_comm r I] }
    (‖re‖+‖im‖) (norm_extendLinear re im hre him)

@[simp] theorem extendLinearCLM_apply (T : V →L[ℝ] W) (x : E) :
    extendLinearCLM re im hre him T x=T (re x)+I • T (im x) := by rfl

end Bost.KK.Complexify
