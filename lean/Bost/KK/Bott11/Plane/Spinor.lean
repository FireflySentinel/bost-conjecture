module

public import Bost.KK.Bott11.Plane.RealForm
public import Bost.KK.BottDirac.SpinMatrix

@[expose] public section
noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
open ContinuousLinearMap Bost.KK.BottDirac

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

variable (𝕜 : Type) [RCLike 𝕜]

abbrev Spin := Fin 2
abbrev HS := PiLp 2 (fun _ : Spin => EucL2 𝕜)
abbrev Op := EucL2 𝕜 →L[𝕜] EucL2 𝕜
abbrev SOp := HS 𝕜 →L[𝕜] HS 𝕜

def tensorMat (A : Matrix Spin Spin 𝕜) (T : Op 𝕜) : SOp 𝕜 := opMatrix (fun i j => A i j • T)

theorem tensorMat_apply (A : Matrix Spin Spin 𝕜) (T : Op 𝕜) (x : HS 𝕜) (i : Spin) :
    tensorMat 𝕜 A T x i = ∑ j, A i j • T (x j) := by simp [tensorMat,opMatrix_apply]

theorem tensorMat_mul (A B : Matrix Spin Spin 𝕜) (T S : Op 𝕜) :
    tensorMat 𝕜 A T * tensorMat 𝕜 B S = tensorMat 𝕜 (A*B) (T*S) := by
  ext1 x
  apply PiLp.ext
  intro i
  change tensorMat 𝕜 A T (tensorMat 𝕜 B S x) i = tensorMat 𝕜 (A*B) (T*S) x i
  simp only [tensorMat_apply,map_sum,map_smul,Finset.smul_sum,smul_smul,Matrix.mul_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  rfl

theorem tensorMat_one_apply (T : Op 𝕜) (x : HS 𝕜) (i : Spin) : tensorMat 𝕜 1 T x i = T (x i) := by
  rw [tensorMat_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

def rep (f : Euc →ᵇ 𝕜) : SOp 𝕜 := tensorMat 𝕜 1 (mulOp f)

theorem rep_apply (f : Euc →ᵇ 𝕜) (x : HS 𝕜) (i : Spin) : rep 𝕜 f x i = mulOp f (x i) :=
  tensorMat_one_apply 𝕜 _ x i

def repHom : (Euc →ᵇ 𝕜) →⋆ₐ[𝕜] SOp 𝕜 where
  toFun := rep 𝕜
  map_one' := by ext1 x; apply PiLp.ext; intro i; simp [rep_apply,mulOp_one]
  map_zero' := by
    ext1 x
    apply PiLp.ext
    intro i
    simp [rep_apply,show mulOp (0 : Euc →ᵇ 𝕜) = 0 from map_zero mulOpCLM]
  map_add' f g := by ext1 x; apply PiLp.ext; intro i; simp [rep_apply,mulOp_add]
  map_mul' f g := by simp [rep,mulOp_mul,tensorMat_mul]
  commutes' a := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    ext1 x
    apply PiLp.ext
    intro i
    simp [rep_apply,mulOp_smul,mulOp_one]
  map_star' f := by
    rw [rep,rep,tensorMat,tensorMat,opMatrix_star]
    congr 1
    funext i j
    rw [mulOp_star,star_smul]
    congr 1
    by_cases h : i = j
    · subst h
      simp
    · rw [Matrix.one_apply_ne h,Matrix.one_apply_ne (Ne.symm h),star_zero]

end Bost.KK.Bott11.Plane
