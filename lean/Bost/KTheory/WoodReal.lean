module

public import Bost.KTheory.Complexification
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Matrix

namespace Bost.KTheory.WoodReal


set_option maxRecDepth 1600
set_option backward.isDefEq.respectTransparency true

universe u v
variable {X : Type u} [NonUnitalNormedRing X] [NormedSpace ℝ X]
    [IsScalarTower ℝ X X] [SMulCommClass ℝ X X]

def conjugate : Cplx X →ₙₐ[ℝ] Cplx X where
  toFun x := ⟨x.re, -x.im⟩
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp [add_comm]
  map_mul' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp

omit [SMulCommClass ℝ X X] in
@[simp] theorem conjugate_re (x : Cplx X) : (conjugate x).re = x.re := rfl
omit [SMulCommClass ℝ X X] in
@[simp] theorem conjugate_im (x : Cplx X) : (conjugate x).im = -x.im := rfl

omit [SMulCommClass ℝ X X] in
theorem continuous_conjugate : Continuous (conjugate (X := X)) :=
  Cplx.continuous_mk Cplx.continuous_re Cplx.continuous_im.neg

omit [SMulCommClass ℝ X X] in
@[simp] theorem conjugate_incl (x : X) : conjugate (Cplx.incl x) = Cplx.incl x := by
  ext <;> simp [Cplx.incl]

def frame (t : I) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1,0; 0,Real.cos (Real.pi*t.val);0,Real.sin (Real.pi*t.val)]

def complexJ : Matrix (Fin 2) (Fin 2) ℝ := !![0,-1;1,0]

theorem frame_isometry (t : I) : (frame t)ᵀ * frame t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame,Matrix.mul_apply,Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi*t.val)]

theorem complexJ_sq : complexJ * complexJ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complexJ,Matrix.mul_apply,Fin.sum_univ_two, Matrix.one_apply]

def frameP (t : I) : Matrix (Fin 3) (Fin 3) ℝ := frame t * (frame t)ᵀ

def frameJ (t : I) : Matrix (Fin 3) (Fin 3) ℝ := frame t * complexJ * (frame t)ᵀ

theorem frameP_sq (t : I) : frameP t * frameP t = frameP t := by
  calc
    _ = frame t * ((frame t)ᵀ * frame t) * (frame t)ᵀ := by simp only [frameP, Matrix.mul_assoc]
    _ = _ := by rw [frame_isometry, Matrix.mul_one]; rfl

theorem frameP_mul_frameJ (t : I) : frameP t * frameJ t = frameJ t := by
  calc
    _ = frame t * ((frame t)ᵀ * frame t) * complexJ * (frame t)ᵀ := by simp only [frameP, frameJ, Matrix.mul_assoc]
    _ = _ := by rw [frame_isometry, Matrix.mul_one]; rfl

theorem frameJ_mul_frameP (t : I) : frameJ t * frameP t = frameJ t := by
  calc
    _ = frame t * complexJ * ((frame t)ᵀ * frame t) * (frame t)ᵀ := by simp only [frameP, frameJ, Matrix.mul_assoc]
    _ = _ := by rw [frame_isometry, Matrix.mul_one]; rfl

theorem frameJ_sq (t : I) : frameJ t * frameJ t = -frameP t := by
  calc
    _ = frame t * complexJ * ((frame t)ᵀ * frame t) * complexJ * (frame t)ᵀ := by simp only [frameJ, Matrix.mul_assoc]
    _ = frame t * (complexJ * complexJ) * (frame t)ᵀ := by rw [frame_isometry, Matrix.mul_one, Matrix.mul_assoc (frame t)]
    _ = _ := by simp [complexJ_sq,frameP]

theorem continuous_frame : Continuous frame := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [frame] <;> fun_prop

theorem continuous_frameP : Continuous frameP := by
  apply continuous_matrix
  intro i j
  change Continuous fun t => ∑ k : Fin 2, frame t i k * frame t j k
  exact continuous_finsetSum _ fun k _ => (continuous_frame.matrix_elem i k).mul (continuous_frame.matrix_elem j k)

theorem continuous_frameJ : Continuous frameJ := by
  apply continuous_matrix
  intro i j
  change Continuous fun t => ∑ k : Fin 2, (∑ l : Fin 2, frame t i l * complexJ l k) * frame t j k
  exact continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun l _ => (continuous_frame.matrix_elem i l).mul continuous_const).mul (continuous_frame.matrix_elem j k)

theorem frameP_end : frameP 1 = frameP 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frameP,frame,Matrix.mul_apply,Fin.sum_univ_two,Real.cos_pi,Real.sin_pi]

theorem frameJ_end : frameJ 1 = -frameJ 0 := by
  ext i j
  simp only [frameJ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [frame,complexJ,Real.cos_pi,Real.sin_pi,Matrix.vecMul, dotProduct,Fin.sum_univ_two,Matrix.transpose_apply]

end Bost.KTheory.WoodReal
