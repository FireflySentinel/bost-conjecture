module

public import Bost.Amenable.HigsonKasparovDeformationTensor
public import Bost.Amenable.HigsonKasparovSchrodingerDirac

@[expose] public noncomputable section

open MeasureTheory
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.Deformation

open Schrodinger (leftPart rightPart)

def realSplitting (m n : ℕ) : RealVec (m+n) ≃ₗᵢ[ℝ] WithLp 2 (RealVec m × RealVec n) where
  toLinearEquiv := (realSplitLinearEquiv m n).trans
    (WithLp.linearEquiv 2 ℝ (RealVec m × RealVec n)).symm
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact (norm_sq_realSplit (m:=m) (n:=n) x).symm

theorem realSplitting_apply (m n : ℕ) (z : RealVec (m+n)) :
    realSplitting m n z=WithLp.toLp 2 (leftPart m n z,rightPart m n z) := rfl

theorem l2Tensor_realSplitting_ae (m n : ℕ) (f : L2 (RealVec m)) (g : L2 (RealVec n)) :
    ⇑(l2Tensor (realSplitting m n) (TensorHilbert.pure f g)) =ᵐ[volume]
      fun z => f (leftPart m n z)*g (rightPart m n z) :=
  l2Tensor_pure_ae (realSplitting m n) f g

theorem operatorTensor_realSplitting_ae (m n : ℕ) (S : Operators (RealVec m))
    (T : Operators (RealVec n)) (f : L2 (RealVec m)) (g : L2 (RealVec n))
    (F : L2 (RealVec (m+n)))
    (hF : ⇑F =ᵐ[volume] fun z => f (leftPart m n z)*g (rightPart m n z)) :
    ⇑(operatorTensor (realSplitting m n) S T F) =ᵐ[volume]
      fun z => (S f) (leftPart m n z)*(T g) (rightPart m n z) := by
  have h : F=l2Tensor (realSplitting m n) (TensorHilbert.pure f g) :=
    Lp.ext (hF.trans (l2Tensor_realSplitting_ae m n f g).symm)
  rw [h,operatorTensor_pure]
  exact l2Tensor_realSplitting_ae m n (S f) (T g)

theorem evaluationZero_deformationTensor_realSplitting (m n : ℕ)
    (x : DeformationAlgebra (RealVec m)) (y : DeformationAlgebra (RealVec n))
    (u v : RealVec (m+n)) :
    evaluationZero (deformationTensor (realSplitting m n) x y) (u,v)=
      evaluationZero x (leftPart m n u,leftPart m n v)*
        evaluationZero y (rightPart m n u,rightPart m n v) := rfl

end Bost.Amenable.HigsonKasparov.Deformation
