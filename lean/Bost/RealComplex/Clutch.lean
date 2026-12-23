module

public import Bost.RealComplex.Tensor
public import Bost.BottInst

@[expose] public section

noncomputable section
open scoped unitInterval Topology Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.RealComplex

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] {M : Type}

def wm (a a' : Matrix J J ℂ) : Matrix (J ⊕ J) (J ⊕ J) ℂ :=
  fromBlocks ((2 : ℂ) • a - a * a' * a) (a * a' - 1) (1 - a' * a) a'

def wi (a a' : Matrix J J ℂ) : Matrix (J ⊕ J) (J ⊕ J) ℂ :=
  fromBlocks a' (1 - a' * a) (a * a' - 1) ((2 : ℂ) • a - a * a' * a)

theorem wm_wi (a a' : Matrix J J ℂ) : wm a a' * wi a a' = 1 := by
  rw [wm, wi, fromBlocks_multiply, ← fromBlocks_one]
  simp only [two_smul]
  congr 1 <;> noncomm_ring

theorem wi_wm (a a' : Matrix J J ℂ) : wi a a' * wm a a' = 1 :=
  mul_eq_one_comm.mp (wm_wi a a')

def cl (a a' : Matrix J J ℂ) : Matrix (J ⊕ J) (J ⊕ J) ℂ := wm a a' * base J ℂ * wi a a'

theorem cl_eq (a a' : Matrix J J ℂ) :
    cl a a' = fromBlocks (((2 : ℂ) • a - a * a' * a) * a')
      (((2 : ℂ) • a - a * a' * a) * (1 - a' * a)) ((1 - a' * a) * a')
      ((1 - a' * a) * (1 - a' * a)) := by
  simp [cl, wm, wi, base, fromBlocks_multiply]

theorem cl_idem (a a' : Matrix J J ℂ) : cl a a' * cl a a' = cl a a' := by
  calc
    _ = wm a a' * base J ℂ * (wi a a' * wm a a') * base J ℂ * wi a a' := by
      simp only [cl, Matrix.mul_assoc]
    _ = _ := by
      rw [wi_wm, Matrix.mul_one, Matrix.mul_assoc (wm a a'), base_idem']
      rfl

theorem cl_one {a a' : Matrix J J ℂ} (h : a * a' = 1) (h' : a' * a = 1) : cl a a' = base J ℂ := by
  rw [cl_eq, h, h', Matrix.one_mul, sub_self, two_smul, add_sub_cancel_right, h]
  simp only [Matrix.zero_mul, Matrix.mul_zero]
  rfl

theorem continuous_wm {Z : Type*} [TopologicalSpace Z] {a a' : Z → Matrix J J ℂ}
    (ha : Continuous a) (ha' : Continuous a') : Continuous fun z => wm (a z) (a' z) :=
  ((ha.const_smul (2 : ℂ)).sub ((ha.matrix_mul ha').matrix_mul ha)).matrix_fromBlocks
    ((ha.matrix_mul ha').sub continuous_const) (continuous_const.sub (ha'.matrix_mul ha)) ha'

theorem continuous_wi {Z : Type*} [TopologicalSpace Z] {a a' : Z → Matrix J J ℂ}
    (ha : Continuous a) (ha' : Continuous a') : Continuous fun z => wi (a z) (a' z) :=
  ha'.matrix_fromBlocks (continuous_const.sub (ha'.matrix_mul ha))
    ((ha.matrix_mul ha').sub continuous_const)
    ((ha.const_smul (2 : ℂ)).sub ((ha.matrix_mul ha').matrix_mul ha))

theorem continuous_cl {Z : Type*} [TopologicalSpace Z] {a a' : Z → Matrix J J ℂ}
    (ha : Continuous a) (ha' : Continuous a') : Continuous fun z => cl (a z) (a' z) :=
  ((continuous_wm ha ha').matrix_mul continuous_const).matrix_mul (continuous_wi ha ha')

theorem cl_blocks (a a' : Matrix J J ℂ) (b b' : Matrix K K ℂ) :
    cl (fromBlocks a 0 0 b) (fromBlocks a' 0 0 b') =
      (fromBlocks (cl a a') 0 0 (cl b b')).submatrix (interleave J K) (interleave J K) := by
  rw [cl_eq, cl_eq, cl_eq, ← fromBlocks_one]
  simp only [fromBlocks_multiply, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero, neg_zero]
  apply Matrix.ext
  rintro ((i | i) | (i | i)) ((j | j) | (j | j)) <;> rfl

end Bost.RealComplex
