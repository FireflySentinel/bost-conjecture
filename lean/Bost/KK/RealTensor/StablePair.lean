module

public import Bost.KK.RealTensor.StableIsometry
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

def creationVector (x : X.alg.carrier) (w : Product X A) :
    (cornerTensor A X D.E.hilbert).V :=
  (productCycle A X).generalTensorCreation D.E.hilbert (D.create x)
    (show (productCycle A X).E.hilbert.V from
      sumMk (productModule A X) (productModule A X) w 0)

theorem creationVector_add_left (x y : X.alg.carrier) (w : Product X A) :
    creationVector A D (x + y) w = creationVector A D x w + creationVector A D y w := by
  unfold creationVector
  rw [map_add, map_add, add_apply]

theorem creationVector_smul_left (r : ℝ) (x : X.alg.carrier) (w : Product X A) :
    creationVector A D (r • x) w = r • creationVector A D x w := by
  unfold creationVector
  rw [map_smul, map_smul, smul_apply]

theorem sumMk_add (w z : Product X A) :
    (show (productCycle A X).E.hilbert.V from
        sumMk (productModule A X) (productModule A X) (w + z) 0) =
      (show (productCycle A X).E.hilbert.V from
          sumMk (productModule A X) (productModule A X) w 0) +
        (show (productCycle A X).E.hilbert.V from
          sumMk (productModule A X) (productModule A X) z 0) :=
  SumSpace.ext rfl (add_zero (0 : Product X A)).symm

theorem sumMk_smul (r : ℝ) (w : Product X A) :
    (show (productCycle A X).E.hilbert.V from
        sumMk (productModule A X) (productModule A X) (r • w) 0) =
      r • (show (productCycle A X).E.hilbert.V from
        sumMk (productModule A X) (productModule A X) w 0) :=
  SumSpace.ext rfl (smul_zero r).symm

def creationLinear : X.alg.carrier ⊗[ℝ] Product X A →ₗ[ℝ] (cornerTensor A X D.E.hilbert).V :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (creationVector A D) (creationVector_add_left A D)
    (creationVector_smul_left A D)
    (fun x w z => by
      unfold creationVector
      rw [sumMk_add, map_add])
    (fun r x w => by
      unfold creationVector
      rw [sumMk_smul, map_smul]))

def productLinear : X.alg.carrier ⊗[ℝ] Product X A →ₗ[ℝ] Product X A :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun x w => productOperator A x w)
    (fun x y w => (leftMultiplierAction (A := A.alg.carrier)
      (NonUnitalStarAlgHom.id ℝ X.alg.carrier) (idInjective (X := X))
      (idIdeal (X := X))).op_add x y w)
    (fun r x w => (leftMultiplierAction (A := A.alg.carrier)
      (NonUnitalStarAlgHom.id ℝ X.alg.carrier) (idInjective (X := X))
      (idIdeal (X := X))).op_smul r x w)
    (fun x w z => (productOperator A x).map_add w z)
    (fun r x w => (productOperator A x).map_smul r w))

theorem creationVector_inner (x y : X.alg.carrier) (w z : Product X A) :
    (cornerTensor A X D.E.hilbert).inner (creationVector A D x w) (creationVector A D y z) =
      star (productOperator A x w) * productOperator A y z := by
  let T := leftMultiplierAction (A := A.alg.carrier)
    (NonUnitalStarAlgHom.id ℝ X.alg.carrier) (idInjective (X := X)) (idIdeal (X := X))
  have h := (productCycle A X).generalTensorCreation_inner D.E.hilbert (D.create x) (D.create y)
    (show (productCycle A X).E.hilbert.V from
      sumMk (productModule A X) (productModule A X) w 0)
    (show (productCycle A X).E.hilbert.V from
      sumMk (productModule A X) (productModule A X) z 0)
  rw [D.create_inner] at h
  refine h.trans ?_
  change star w * T.op (star x * y) z + star (0 : Product X A) * T.op (star x * y) 0 =
    star (T.op x w) * T.op y z
  rw [star_zero, zero_mul, add_zero, T.op_mul, T.op_adjoint]

theorem creationLinear_inner (s t : X.alg.carrier ⊗[ℝ] Product X A) :
    (cornerTensor A X D.E.hilbert).inner (creationLinear A D s) (creationLinear A D t) =
      star (productLinear A s) * productLinear A t := by
  induction s with
  | add s₁ s₂ h₁ h₂ =>
    rw [map_add, map_add, HilbertModule.inner_add_left, h₁, h₂, star_add, add_mul]
  | tmul x w =>
    induction t with
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, HilbertModule.inner_add, h₁, h₂, mul_add]
    | tmul y z => exact creationVector_inner A D x y w z

theorem creationLinear_norm (s : X.alg.carrier ⊗[ℝ] Product X A) :
    ‖creationLinear A D s‖ = ‖productLinear A s‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h : ‖star (productLinear A s) * productLinear A s‖ =
      ‖productLinear A s‖ * ‖productLinear A s‖ := CStarRing.norm_star_mul_self
  rw [← (cornerTensor A X D.E.hilbert).inner_norm, creationLinear_inner]
  exact h.trans (pow_two _).symm

theorem dense_productLinear : Dense (Set.range (productLinear (X := X) A)) := by
  let S : Submodule ℝ (Product X A) :=
    (LinearMap.range (productLinear (X := X) A)).topologicalClosure
  have hmul (x y : X.alg.carrier) (a : A.alg.carrier) : tmul (x * y) a ∈ S := by
    refine Submodule.le_topologicalClosure _ ⟨x ⊗ₜ tmul y a, ?_⟩
    change leftOperator (NonUnitalStarAlgHom.id ℝ X.alg.carrier) (idInjective (X := X))
      (idIdeal (X := X)) x (tmul y a) = tmul (x * y) a
    rw [leftOperator_tmul]
    exact congrArg (fun z => tmul z a) (map_idealAct (NonUnitalStarAlgHom.id ℝ X.alg.carrier)
      (idInjective (X := X)) (idIdeal (X := X)) x y)
  have hS : IsClosed (S : Set (Product X A)) := Submodule.isClosed_topologicalClosure _
  have htm (z : X.alg.carrier) (a : A.alg.carrier) : tmul z a ∈ S := by
    have hc : Continuous fun z : X.alg.carrier => tmul z a :=
      (continuous_tmul X.alg.carrier A.alg.carrier).comp (continuous_id.prodMk continuous_const)
    let T : Submodule ℝ X.alg.carrier :=
      S.comap ((tens X.alg.carrier A.alg.carrier) ∘ₗ
        (TensorProduct.mk ℝ X.alg.carrier A.alg.carrier).flip a)
    have h : Submodule.span ℝ (Set.range fun p : X.alg.carrier × X.alg.carrier => p.1 * star p.2)
        ≤ T := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨x, y⟩, rfl⟩
      exact hmul x (star y) a
    exact closure_minimal (s := (Submodule.span ℝ (Set.range fun p : X.alg.carrier ×
        X.alg.carrier => p.1 * star p.2) : Set X.alg.carrier)) h (hS.preimage hc)
      (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 z)
  have htens (s : X.alg.carrier ⊗[ℝ] A.alg.carrier) : tens _ _ s ∈ S := by
    induction s with
    | add s t hs ht => rw [map_add]; exact S.add_mem hs ht
    | tmul z a => exact htm z a
  have hd : Dense (S : Set (Product X A)) := by
    refine (denseRange_tens (D := X.alg.carrier) (A := A.alg.carrier)).mono ?_ |>.of_closure
    · rintro _ ⟨s, rfl⟩
      exact subset_closure (htens s)
  intro z
  have := hd z
  rw [hS.closure_eq] at this
  exact this

end Bost.KK.RealTensor
