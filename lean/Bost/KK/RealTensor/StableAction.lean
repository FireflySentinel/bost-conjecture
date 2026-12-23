module

public import Bost.KK.RealTensor.StablePair
public import Bost.KK.RealTensor.RealTarget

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

def cornerAmplificationHom :
    K.alg.carrier →⋆ₙₐ[ℝ] (cornerTensor A X D.E.hilbert).adjointable :=
  (NonUnitalStarAlgHom.ofClass
    ((productCycle A X).tensorAmpHom D.E.hilbert)).comp κ

def cornerOperator : X.alg.carrier ⊗[ℝ] A.alg.carrier →ₗ[ℝ]
    (cornerTensor A X D.E.hilbert).adjointable :=
  commutingLinear (LinearMap.ofClass (cornerAmplificationHom A D κ))
      (LinearMap.ofClass (secondHom A X D.E.hilbert)) ∘ₗ
    TensorProduct.map (LinearMap.ofClass j) LinearMap.id

theorem amplification_second_creation (M : HilbertModule ℝ X.alg.carrier) (S : M.adjointable)
    (a : A.alg.carrier) (x : M.V) (y : (productCycle A X).E.hilbert.V) :
    ((productCycle A X).tensorAmpHom M S * secondHom A X M a).val
        ((productCycle A X).generalTensorCreation M x y) =
      (productCycle A X).generalTensorCreation M (S.val x) (secondOperator A X a y) :=
  (congrArg ((productCycle A X).tensorAmpHom M S).val
    (amplifiedSecond_creation A X M a x y)).trans
      ((productCycle A X).tensorAmpHom_creation M S _ _)

include hj in
theorem cornerOperator_elementary (b x : X.alg.carrier) (a : A.alg.carrier) (w : Product X A) :
    ((productCycle A X).tensorAmpHom D.E.hilbert (κ (j b)) *
        secondHom A X D.E.hilbert a).val (creationVector A D x w) =
      creationVector A D (b * x) (rightOperator a w) := by
  have h₁ : (κ (j b)).val (D.create x) = D.create (b * x) := by
    rw [hj]
    change D.create (b * D.annihilate (D.create x)) = D.create (b * x)
    rw [D.annihilate_create]
  have h₂ : secondOperator A X a (show (productCycle A X).E.hilbert.V from
        sumMk (productModule A X) (productModule A X) w 0) =
      (show (productCycle A X).E.hilbert.V from
        sumMk (productModule A X) (productModule A X) (rightOperator a w) 0) :=
    SumSpace.ext rfl (map_zero (rightOperator a : Product X A →L[ℝ] Product X A))
  exact (amplification_second_creation A D.E.hilbert (κ (j b)) a (D.create x) _).trans
    (congrArg₂ (fun p q => (productCycle A X).generalTensorCreation D.E.hilbert p q) h₁ h₂)

theorem cornerOperator_tmul (b : X.alg.carrier) (a : A.alg.carrier) :
    cornerOperator A D κ j (b ⊗ₜ a) =
      (productCycle A X).tensorAmpHom D.E.hilbert (κ (j b)) *
        secondHom A X D.E.hilbert a := rfl

theorem exists_action_of_elementary {P Q R H C : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup Q] [Module ℝ Q] [AddCommGroup R] [Module ℝ R] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NonUnitalNormedRing C] [NormedSpace ℝ C]
    (V : P ⊗[ℝ] C →ₗ[ℝ] H) (m : P ⊗[ℝ] C →ₗ[ℝ] C) (O : Q ⊗[ℝ] R →ₗ[ℝ] (H →L[ℝ] H))
    (τ : Q ⊗[ℝ] R →ₗ[ℝ] C)
    (h : ∀ b a x w, ∃ t, O (b ⊗ₜ a) (V (x ⊗ₜ w)) = V t ∧ m t = τ (b ⊗ₜ a) * m (x ⊗ₜ w))
    (s : Q ⊗[ℝ] R) (t : P ⊗[ℝ] C) : ∃ t', O s (V t) = V t' ∧ m t' = τ s * m t := by
  induction s with
  | add s₁ s₂ h₁ h₂ =>
    obtain ⟨t₁, e₁, f₁⟩ := h₁
    obtain ⟨t₂, e₂, f₂⟩ := h₂
    refine ⟨t₁ + t₂, ?_, ?_⟩
    · rw [map_add, map_add, add_apply, e₁, e₂]
    · rw [map_add, map_add, f₁, f₂, add_mul]
  | tmul b a =>
    induction t with
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨u₁, e₁, f₁⟩ := h₁
      obtain ⟨u₂, e₂, f₂⟩ := h₂
      refine ⟨u₁ + u₂, ?_, ?_⟩
      · rw [map_add, map_add, map_add, e₁, e₂]
      · rw [map_add, map_add, f₁, f₂, mul_add]
    | tmul x w => exact h b a x w

def cornerOperatorCLM : X.alg.carrier ⊗[ℝ] A.alg.carrier →ₗ[ℝ]
    ((cornerTensor A X D.E.hilbert).V →L[ℝ] (cornerTensor A X D.E.hilbert).V) :=
  (cornerTensor A X D.E.hilbert).adjointable.val.toLinearMap ∘ₗ cornerOperator A D κ j

theorem cornerOperatorCLM_tmul (b : X.alg.carrier) (a : A.alg.carrier) :
    cornerOperatorCLM A D κ j (b ⊗ₜ a) =
      ((productCycle A X).tensorAmpHom D.E.hilbert (κ (j b)) *
        secondHom A X D.E.hilbert a).val := rfl

include hj in
theorem cornerOperator_base (b : X.alg.carrier) (a : A.alg.carrier) (x : X.alg.carrier)
    (w : Product X A) : ∃ t : X.alg.carrier ⊗[ℝ] Product X A,
      cornerOperatorCLM A D κ j (b ⊗ₜ a) (creationLinear A D (x ⊗ₜ w)) = creationLinear A D t ∧
        productLinear A t = tens X.alg.carrier A.alg.carrier (b ⊗ₜ a) *
          productLinear A (x ⊗ₜ w) := by
  refine ⟨(b * x) ⊗ₜ rightOperator a w, ?_, ?_⟩
  · rw [cornerOperatorCLM_tmul]
    exact cornerOperator_elementary A D κ j hj b x a w
  · let T := leftMultiplierAction (A := A.alg.carrier)
      (NonUnitalStarAlgHom.id ℝ X.alg.carrier) (idInjective (X := X)) (idIdeal (X := X))
    change T.op (b * x) (rightOperator a w) = tmul b a * T.op x w
    rw [T.op_mul]
    change productOperator A b (productOperator A x (rightOperator a w)) = _
    rw [productOperator_rightOperator]
    exact leftRightOperator_eq_mul A b a _

include hj in
theorem cornerOperator_action (s : X.alg.carrier ⊗[ℝ] A.alg.carrier)
    (t : X.alg.carrier ⊗[ℝ] Product X A) : ∃ t' : X.alg.carrier ⊗[ℝ] Product X A,
      cornerOperatorCLM A D κ j s (creationLinear A D t) = creationLinear A D t' ∧
        productLinear A t' = tens X.alg.carrier A.alg.carrier s * productLinear A t :=
  exists_action_of_elementary (creationLinear A D) (productLinear A) (cornerOperatorCLM A D κ j)
    (tens X.alg.carrier A.alg.carrier) (cornerOperator_base A D κ j hj) s t

end Bost.KK.RealTensor
