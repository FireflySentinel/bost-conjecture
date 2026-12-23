module

public import Bost.LocallyCompact.RelativeIndex
public import Bost.Ell1

@[expose] public section

noncomputable section
open scoped Matrix.Norms.Operator

namespace Bost.LocallyCompact

variable {I J D : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [NormedRing D]

theorem flatRelativeIndex_correct (p : Matrix I I D) (j : Matrix J I D) (read b : Matrix I J D)
    (e f : Matrix J J D) (hp : p*p = p) (hread : read*j = 1) (hb : p*b = b)
    (hej : e*j = j) (hfj : f*j = 0) (hbf : b*f = 0) (hcf : read*f = 0) (hff : f*f = f) :
    let b' := correctInitial p j read b
    let F := j*b'+f
    F*F = F ∧ (j*p)*b' = j*b' ∧ b'*(j*p) = p ∧
      ‖relativeIndex e f (j*b) 0-F‖ ≤ ‖j‖*‖b*j-p‖*(‖b‖+‖read‖) := by
  dsimp only
  let b' := correctInitial p j read b
  have hB : p*b' = b' := mul_correctInitial p j read b hp
  have hJ : b'*j = p := correctInitial_mul p j read b hread
  have hb'f : b'*f = 0 := by
    dsimp only [b']
    rw [correctInitial,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,hbf,hcf,Matrix.mul_zero,Matrix.mul_zero,add_zero]
  have h₁ : (j*b')*(j*b') = j*b' := initial_idempotent p j read b hp hread
  have h₂ : (j*b')*f = 0 := by rw [Matrix.mul_assoc,hb'f,Matrix.mul_zero]
  have h₃ : f*(j*b') = 0 := by rw [← Matrix.mul_assoc,hfj,Matrix.zero_mul]
  have hi : (j*b'+f)*(j*b'+f) = j*b'+f := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,h₁,h₂,h₃,hff,add_zero,zero_add]
  refine ⟨hi,?_,?_,?_⟩
  · rw [Matrix.mul_assoc,hB]
  · rw [← Matrix.mul_assoc,hJ,hp]
  have hE : relativeIndex e f (j*b) 0 = (j*b)^2+f := by
    simp only [relativeIndex,mul_zero,add_zero,zero_add,mul_sub,mul_one]
    rw [pow_two,← Matrix.mul_assoc e (j*b),← Matrix.mul_assoc e j,hej,
      ← Matrix.mul_assoc f (j*b),← Matrix.mul_assoc f j,hfj,Matrix.zero_mul,Matrix.zero_mul,sub_zero]
  have heq : (j*b)^2-j*b' = j*(b*j-p)*b+j*(b*j-p)*read := by
    have hprod : (j*b)^2-j*b = j*(b*j-p)*b := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc j p b,hb,pow_two]
      simp only [Matrix.mul_assoc]
    have hchange : j*b-j*b' = j*(b*j-p)*read := by
      have h := correctInitial_sub p j read b hb
      change b'-b = _ at h
      rw [← Matrix.mul_sub,← neg_sub b' b,h,← Matrix.neg_mul,← neg_sub,← Matrix.mul_assoc]
      rw [neg_neg]
    rw [← hprod,← hchange]
    abel
  rw [hE,add_sub_add_right_eq_sub,heq]
  refine (norm_add_le _ _).trans ?_
  have hbound₁ := (Matrix.linfty_opNorm_mul (j*(b*j-p)) b).trans
    (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul j (b*j-p)) (norm_nonneg _))
  have hbound₂ := (Matrix.linfty_opNorm_mul (j*(b*j-p)) read).trans
    (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul j (b*j-p)) (norm_nonneg _))
  exact (add_le_add hbound₁ hbound₂).trans_eq (by ring)

end Bost.LocallyCompact
