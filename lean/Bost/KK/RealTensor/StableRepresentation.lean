module

public import Bost.KK.RealTensor.StableAction

@[expose] public noncomputable section

open ContinuousLinearMap Complex
open scoped TensorProduct

namespace Bost.KK.RealTensor

open Analytic Statement KK.Group KK.Fiber Existence Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (A : Obj.{u} ℝ G) {X : Obj.{u} ℝ PUnit.{1}} (D : CornerData X)
  {K : Obj.{u} ℝ PUnit.{1}} (κ : K.alg.carrier →⋆ₙₐ[ℝ] D.E.hilbert.adjointable)
  (j : X.alg.carrier →⋆ₙₐ[ℝ] K.alg.carrier) (hj : ∀ b, κ (j b) = CornerData.cornerAdj D b)

theorem amplification_commute (M : HilbertModule ℝ X.alg.carrier) (S : M.adjointable)
    (a : A.alg.carrier) :
    (productCycle A X).tensorAmpHom M S * secondHom A X M a =
      secondHom A X M a * (productCycle A X).tensorAmpHom M S := by
  refine Subtype.ext (amplifiedSecond_hom_ext A X M fun x y => ?_)
  refine (amplification_second_creation A M S a x y).trans ?_
  exact ((congrArg (amplifiedSecond A X M a)
    ((productCycle A X).tensorAmpHom_creation M S x y)).trans
      (amplifiedSecond_creation A X M a (S.val x) y)).symm

end Bost.KK.RealTensor
