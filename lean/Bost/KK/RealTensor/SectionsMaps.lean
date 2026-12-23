module

public import Bost.KK.RealTensor.Sections

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.KK.RealTensor

universe u

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] {E A : Type u}
  [NonUnitalNormedRing E] [StarRing E] [CStarRing E] [NormedSpace ℝ E] [StarModule ℝ E]
  [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

theorem norm_tmul_le (e : E) (a : A) : ‖(tmul e a : Carrier E A)‖ ≤ ‖e‖ * ‖a‖ :=
  lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun i => (choice i).norm_elementary_le e a

def evaluationHom (t : T) : C(T, E) →⋆ₙₐ[ℝ] E where
  toFun f := f t
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

def constantHom : E →⋆ₙₐ[ℝ] C(T, E) where
  toFun e := ContinuousMap.const T e
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

end Bost.KK.RealTensor
