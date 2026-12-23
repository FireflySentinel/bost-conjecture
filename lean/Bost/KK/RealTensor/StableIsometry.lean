module

public import Bost.KK.RealTensor.StableTensor
public import Bost.KK.RealTensor.Object
public import Bost.Criterion.Universal.Morita

@[expose] public noncomputable section

open ContinuousLinearMap Complex
open scoped TensorProduct

namespace Bost.KK.RealTensor

open Analytic Statement KK.Group KK.Fiber Existence Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (A : Obj.{u} ℝ G) (X : Obj.{u} ℝ PUnit.{1})
  (M : HilbertModule ℝ X.alg.carrier)

theorem amplifiedSecond_hom_ext
    {S T : (cornerTensor A X M).V →L[ℝ] (cornerTensor A X M).V}
    (h : ∀ x y, S ((productCycle A X).generalTensorCreation M x y) =
      T ((productCycle A X).generalTensorCreation M x y)) : S = T :=
  (productCycle A X).tensor_ext M h

theorem amplifiedSecond_adjoint (a : A.alg.carrier) :
    (cornerTensor A X M).IsAdjoint (amplifiedSecond A X M a) (amplifiedSecond A X M (star a)) := by
  have h (t s : (cornerPre A X M).X) :
      (cornerPre A X M).pair (rawSecond A X M (secondOperator A X a) t) s =
        (cornerPre A X M).pair t (rawSecond A X M (secondOperator A X (star a)) s) := by
    induction t using rawTensor_induction with
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, PreHilbert.pair_add_left, PreHilbert.pair_add_left, h₁, h₂]
    | tmul x y =>
      induction s using rawTensor_induction with
      | add s₁ s₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
      | tmul x' y' =>
        have h₁ := cornerPre_pair_tmul A X M x x' (secondOperator A X a y) y'
        have h₂ := cornerPre_pair_tmul A X M x x' y (secondOperator A X (star a) y')
        rw [secondOperator_representation] at h₂
        exact h₁.trans ((secondOperator_adjoint A X a y _).trans h₂.symm)
  intro u v
  have hu (s : (cornerPre A X M).X) (u : (cornerTensor A X M).V) :
      (cornerTensor A X M).inner (amplifiedSecond A X M a u) ((cornerPre A X M).embed s) =
        (cornerTensor A X M).inner u
          (amplifiedSecond A X M (star a) ((cornerPre A X M).embed s)) := by
    refine (cornerPre A X M).denseRange_embed.induction_on u (isClosed_eq ?_ ?_) fun t => ?_
    · have h : (fun u => (cornerTensor A X M).inner (amplifiedSecond A X M a u)
          ((cornerPre A X M).embed s)) = fun u => star ((cornerTensor A X M).innerCLM
            ((cornerPre A X M).embed s) (amplifiedSecond A X M a u)) :=
        funext fun u => ((cornerTensor A X M).inner_star _ _).symm
      rw [h]
      exact continuous_star.comp (((cornerTensor A X M).innerCLM _).continuous.comp
        (amplifiedSecond A X M a).continuous)
    · have h : (fun u => (cornerTensor A X M).inner u
          (amplifiedSecond A X M (star a) ((cornerPre A X M).embed s))) =
          fun u => star ((cornerTensor A X M).innerCLM
            (amplifiedSecond A X M (star a) ((cornerPre A X M).embed s)) u) :=
        funext fun u => ((cornerTensor A X M).inner_star _ _).symm
      rw [h]
      exact continuous_star.comp ((cornerTensor A X M).innerCLM _).continuous
    · have e₁ : amplifiedSecond A X M a ((cornerPre A X M).embed t) =
          (cornerPre A X M).embed (rawSecond A X M (secondOperator A X a) t) :=
        (cornerPre A X M).extend_embed _ _ _ _ _ _
      have e₂ : amplifiedSecond A X M (star a) ((cornerPre A X M).embed s) =
          (cornerPre A X M).embed (rawSecond A X M (secondOperator A X (star a)) s) :=
        (cornerPre A X M).extend_embed _ _ _ _ _ _
      rw [e₁, e₂]
      exact ((cornerPre A X M).inner_embed _ _).trans
        ((h t s).trans ((cornerPre A X M).inner_embed _ _).symm)
  refine (cornerPre A X M).denseRange_embed.induction_on v (isClosed_eq ?_ ?_) fun s => hu s u
  · exact ((cornerTensor A X M).innerCLM (amplifiedSecond A X M a u)).continuous
  · exact ((cornerTensor A X M).innerCLM u).continuous.comp
      (amplifiedSecond A X M (star a)).continuous

def secondAdjointable (a : A.alg.carrier) : (cornerTensor A X M).adjointable :=
  ⟨amplifiedSecond A X M a, amplifiedSecond A X M (star a), amplifiedSecond_adjoint A X M a⟩

theorem secondOperator_smul (r : ℝ) (a : A.alg.carrier) (y : (productCycle A X).E.hilbert.V) :
    secondOperator A X (r • a) y = r • secondOperator A X a y :=
  SumSpace.ext ((rightMultiplierAction (J := X.alg.carrier) (A := A.alg.carrier)).op_smul r a _)
    ((rightMultiplierAction (J := X.alg.carrier) (A := A.alg.carrier)).op_smul r a _)

theorem secondOperator_zero (y : (productCycle A X).E.hilbert.V) :
    secondOperator A X 0 y = 0 := by
  have h (w : Product X A) : rightOperator (0 : A.alg.carrier) w = 0 := by
    change (rightMultiplierAction (J := X.alg.carrier) (A := A.alg.carrier)).op 0 w = 0
    rw [← zero_smul ℝ (0 : A.alg.carrier), MultiplierAction.op_smul, zero_smul]
  exact SumSpace.ext (h _) (h _)

theorem secondOperator_add (a b : A.alg.carrier) (y : (productCycle A X).E.hilbert.V) :
    secondOperator A X (a + b) y = secondOperator A X a y + secondOperator A X b y :=
  SumSpace.ext ((rightMultiplierAction (J := X.alg.carrier) (A := A.alg.carrier)).op_add a b _)
    ((rightMultiplierAction (J := X.alg.carrier) (A := A.alg.carrier)).op_add a b _)

theorem secondOperator_mul (a b : A.alg.carrier) (y : (productCycle A X).E.hilbert.V) :
    secondOperator A X (a * b) y = secondOperator A X a (secondOperator A X b y) :=
  SumSpace.ext ((rightMultiplierAction (J := X.alg.carrier) (A := A.alg.carrier)).op_mul a b _)
    ((rightMultiplierAction (J := X.alg.carrier) (A := A.alg.carrier)).op_mul a b _)

theorem amplifiedSecond_smul (r : ℝ) (a : A.alg.carrier) :
    amplifiedSecond A X M (r • a) = r • amplifiedSecond A X M a :=
  amplifiedSecond_hom_ext A X M fun x y =>
    (amplifiedSecond_creation A X M (r • a) x y).trans
      ((congrArg ((productCycle A X).generalTensorCreation M x) (secondOperator_smul A X r a y)).trans
        ((((productCycle A X).generalTensorCreation M x).map_smul r _).trans
          (congrArg (fun z : (cornerTensor A X M).V => r • z)
            (amplifiedSecond_creation A X M a x y).symm)))

theorem amplifiedSecond_zero : amplifiedSecond A X M 0 = 0 :=
  amplifiedSecond_hom_ext A X M fun x y =>
    (amplifiedSecond_creation A X M 0 x y).trans
      ((congrArg ((productCycle A X).generalTensorCreation M x) (secondOperator_zero A X y)).trans
        ((productCycle A X).generalTensorCreation M x).map_zero)

theorem amplifiedSecond_add (a b : A.alg.carrier) :
    amplifiedSecond A X M (a + b) = amplifiedSecond A X M a + amplifiedSecond A X M b :=
  amplifiedSecond_hom_ext A X M fun x y =>
    (amplifiedSecond_creation A X M (a + b) x y).trans
      ((congrArg ((productCycle A X).generalTensorCreation M x) (secondOperator_add A X a b y)).trans
        ((((productCycle A X).generalTensorCreation M x).map_add _ _).trans
          (congrArg₂ (fun z w : (cornerTensor A X M).V => z + w)
            (amplifiedSecond_creation A X M a x y).symm
            (amplifiedSecond_creation A X M b x y).symm)))

theorem amplifiedSecond_mul (a b : A.alg.carrier) :
    amplifiedSecond A X M (a * b) =
      (amplifiedSecond A X M a).comp (amplifiedSecond A X M b) :=
  amplifiedSecond_hom_ext A X M fun x y =>
    (amplifiedSecond_creation A X M (a * b) x y).trans
      ((congrArg ((productCycle A X).generalTensorCreation M x) (secondOperator_mul A X a b y)).trans
        ((amplifiedSecond_creation A X M a x (secondOperator A X b y)).symm.trans
          (congrArg (amplifiedSecond A X M a) (amplifiedSecond_creation A X M b x y).symm)))

def secondHom : A.alg.carrier →⋆ₙₐ[ℝ] (cornerTensor A X M).adjointable where
  toFun := secondAdjointable A X M
  map_smul' r a := Subtype.ext (amplifiedSecond_smul A X M r a)
  map_zero' := Subtype.ext (amplifiedSecond_zero A X M)
  map_add' a b := Subtype.ext (amplifiedSecond_add A X M a b)
  map_mul' a b := Subtype.ext (amplifiedSecond_mul A X M a b)
  map_star' a := Subtype.ext
    ((((cornerTensor A X M).isAdjoint_star (secondAdjointable A X M a)).unique
      (amplifiedSecond_adjoint A X M a)).symm)

end Bost.KK.RealTensor
