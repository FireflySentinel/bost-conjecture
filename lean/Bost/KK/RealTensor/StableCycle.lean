module

public import Bost.KK.RealTensor.Stable

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.KK.RealTensor

open Analytic Statement KK.Group

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (A : Obj.{u} ℝ G) (X : Obj.{u} ℝ PUnit.{1})

abbrev productModule : HilbertModule ℝ (Product X A) :=
  (selfEquivariantModule (productSelfAction (X := X) A)).hilbert

abbrev productEquivariant : EquivariantHilbertModule (productSelfAction (X := X) A) :=
  sumEquivariant (selfEquivariantModule (productSelfAction (X := X) A))
    (selfEquivariantModule (productSelfAction (X := X) A))

abbrev productDouble : HilbertModule ℝ (Product X A) := (productEquivariant A X).hilbert

theorem productModule_countablyGenerated : (productModule A X).CountablyGenerated :=
  self_countablyGenerated (RealCStar.mem_closure_span_mul_star_rclike (isCStar _ _))

theorem productDouble_countablyGenerated : (productDouble A X).CountablyGenerated :=
  sum_countablyGenerated (productModule_countablyGenerated A X)
    (productModule_countablyGenerated A X)

def productGradingCLM : (productDouble A X).V →L[ℝ] (productDouble A X).V :=
  diagOp (productModule A X) (productModule A X) (ContinuousLinearMap.id ℝ _)
    (-ContinuousLinearMap.id ℝ _)

theorem productGradingCLM_adjoint :
    (productDouble A X).IsAdjoint (productGradingCLM A X) (productGradingCLM A X) := by
  refine diagOp_isAdjoint (productModule A X) (productModule A X) (fun _ _ => rfl) fun x y => ?_
  change star (-(show Product X A from x)) * (show Product X A from y) =
    star (show Product X A from x) * -(show Product X A from y)
  rw [star_neg]
  exact (neg_mul _ _).trans (mul_neg _ _).symm

def productGrading : (productDouble A X).adjointable :=
  ⟨productGradingCLM A X, productGradingCLM A X, productGradingCLM_adjoint A X⟩

theorem productGrading_star : star (productGrading A X) = productGrading A X :=
  Subtype.ext (((productDouble A X).isAdjoint_star _).unique (productGradingCLM_adjoint A X))

theorem productGrading_square : productGrading A X * productGrading A X = 1 := by
  refine Subtype.ext (ContinuousLinearMap.ext fun z => SumSpace.ext rfl ?_)
  exact neg_neg _

def productSwap : (productDouble A X).adjointable := swapAdj (productModule A X)

theorem productSwap_odd :
    productGrading A X * productSwap A X = -(productSwap A X * productGrading A X) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun z => SumSpace.ext ?_ rfl)
  exact (neg_neg _).symm

theorem productSwap_star : star (productSwap A X) = productSwap A X :=
  Subtype.ext (((productDouble A X).isAdjoint_star _).unique fun _ _ => add_comm _ _)

def productDoubleRepresentation (b : X.alg.carrier) :
    (productDouble A X).V →L[ℝ] (productDouble A X).V :=
  productRepresentation A b

theorem productEquivariant_act (g : PUnit.{1}) (w : (productDouble A X).V) :
    (productEquivariant A X).act g w = w := SumSpace.ext rfl rfl

theorem productEquivariant_translateMap (g : PUnit.{1})
    (T : (productDouble A X).V →L[ℝ] (productDouble A X).V) :
    (productEquivariant A X).translateMap g T = T := by
  refine ContinuousLinearMap.ext fun w => ?_
  change (productEquivariant A X).act g (T ((productEquivariant A X).act g⁻¹ w)) = T w
  rw [productEquivariant_act, productEquivariant_act]

def productCycleRepresentation : X.alg.carrier →ₙₐ[ℝ]
    ((productDouble A X).V →L[ℝ] (productDouble A X).V) :=
  productRepresentation A

theorem productCycle_representation_star (b : X.alg.carrier) :
    (productDouble A X).IsAdjoint (productCycleRepresentation A X b)
      (productCycleRepresentation A X (star b)) :=
  diagOp_isAdjoint (productModule A X) (productModule A X) (productOperator_adjoint A b)
    (productOperator_adjoint A b)

theorem productCycle_even (b : X.alg.carrier) :
    (productGrading A X).val * productCycleRepresentation A X b =
      productCycleRepresentation A X b * (productGrading A X).val := by
  refine ContinuousLinearMap.ext fun z => SumSpace.ext rfl ?_
  change -(productOperator A b z.2) = productOperator A b (-z.2)
  rw [map_neg]

theorem productSwap_commutator (b : X.alg.carrier) :
    (productSwap A X).val * productCycleRepresentation A X b -
      productCycleRepresentation A X b * (productSwap A X).val = 0 := by
  refine sub_eq_zero.2 (ContinuousLinearMap.ext fun z => ?_)
  exact SumSpace.ext rfl rfl

theorem productSwap_square_sub : (productSwap A X).val * (productSwap A X).val - 1 = 0 := by
  refine sub_eq_zero.2 (ContinuousLinearMap.ext fun z => ?_)
  exact SumSpace.ext rfl rfl

theorem mul_mem_of_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ (V →L[ℝ] V)) {T U : V →L[ℝ] V} (h : T = 0) : T * U ∈ S := by
  rw [h, zero_mul]
  exact S.zero_mem

theorem productCycle_commutator (b : X.alg.carrier) :
    (productSwap A X).val * productCycleRepresentation A X b -
      productCycleRepresentation A X b * (productSwap A X).val ∈
      (productEquivariant A X).hilbert.compactOperators := by
  rw [productSwap_commutator]
  exact Submodule.zero_mem _

theorem productCycle_square (b : X.alg.carrier) :
    ((productSwap A X).val * (productSwap A X).val - 1) * productCycleRepresentation A X b ∈
      (productEquivariant A X).hilbert.compactOperators := by
  exact mul_mem_of_eq_zero _ (productSwap_square_sub A X)

theorem productCycle_adjoint (b : X.alg.carrier) :
    ((productSwap A X).val - (star (productSwap A X)).val) * productCycleRepresentation A X b ∈
      (productEquivariant A X).hilbert.compactOperators := by
  exact mul_mem_of_eq_zero _ (sub_eq_zero.2
    (congrArg Subtype.val (productSwap_star A X).symm))

theorem productCycle_equivariance (g : PUnit.{1}) (b : X.alg.carrier) :
    ((productEquivariant A X).translateMap g (productSwap A X).val - (productSwap A X).val) *
        productCycleRepresentation A X b ∈ (productEquivariant A X).hilbert.compactOperators := by
  exact mul_mem_of_eq_zero _ (sub_eq_zero.2
    (productEquivariant_translateMap A X g (productSwap A X).val))

def productCycle : KasparovCycle X.alg.action (productSelfAction (X := X) A) where
  E := productEquivariant A X
  countablyGenerated := productDouble_countablyGenerated A X
  grading := productGrading A X
  grading_star := productGrading_star A X
  grading_square := productGrading_square A X
  grading_equivariant g := Subtype.ext (productEquivariant_translateMap A X g _)
  representation := productCycleRepresentation A X
  representation_star := productCycle_representation_star A X
  representation_bound := productRepresentation_norm_le A
  representation_even := productCycle_even A X
  representation_equivariant g b := by
    have h : X.alg.action g b = b := by
      rw [Subsingleton.elim g 1]
      exact X.alg.action.one_apply b
    rw [h]
    exact productEquivariant_translateMap A X g _
  operator := productSwap A X
  operator_odd := productSwap_odd A X
  compact_commutator := productCycle_commutator A X
  compact_square := productCycle_square A X
  compact_adjoint := productCycle_adjoint A X
  compact_equivariance := productCycle_equivariance A X

end Bost.KK.RealTensor
