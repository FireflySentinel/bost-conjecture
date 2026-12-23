module

public import Bost.KK.RealTensor.StableRepresentation
public import Bost.KK.RealTensor.ActionBound
public import Bost.KK.RealCStar.Adjointable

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

theorem cornerPair_bound (s : X.alg.carrier ⊗[ℝ] A.alg.carrier) :
    ‖cornerOperatorCLM A D κ j s‖ ≤
      ‖mapCLM j (NonUnitalStarAlgHom.id ℝ A.alg.carrier) (tens _ _ s)‖ := by
  have : Fact (IsCStar ℝ (cornerTensor A X D.E.hilbert).adjointable) :=
    ⟨RealCStar.adjointable_isCStar _⟩
  have h₁ : mapCLM j (NonUnitalStarAlgHom.id ℝ A.alg.carrier) (tens _ _ s) =
      tens K.alg.carrier A.alg.carrier
        (TensorProduct.map (LinearMap.ofClass j) LinearMap.id s) := by
    induction s with
    | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]
    | tmul b a => exact mapCLM_tmul j (NonUnitalStarAlgHom.id ℝ A.alg.carrier) b a
  have h₂ := norm_commutingLinear_le (cornerAmplificationHom A D κ) (secondHom A X D.E.hilbert)
    (fun k a => amplification_commute A D.E.hilbert (κ k) a)
    (TensorProduct.map (LinearMap.ofClass j) LinearMap.id s)
  rw [h₁]
  exact h₂

include hj in
theorem norm_le_norm_map_corner (x : Product X A) :
    ‖x‖ ≤ ‖map j (NonUnitalStarAlgHom.id ℝ A.alg.carrier) x‖ :=
  norm_le_of_action (creationLinear A D) (productLinear A) (cornerOperatorCLM A D κ j)
    (tens X.alg.carrier A.alg.carrier)
    (mapCLM j (NonUnitalStarAlgHom.id ℝ A.alg.carrier)) (creationLinear_norm A D)
    (cornerOperator_action A D κ j hj) (cornerPair_bound A D κ j) (dense_productLinear A)
    denseRange_tens x

end Bost.KK.RealTensor
