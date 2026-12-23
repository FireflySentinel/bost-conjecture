module

public import Bost.Criterion.Haar.Lift
public import Bost.Criterion.Haar.ReducedUntwistK
public import Bost.LocallyCompact.HaarRegularCoefficientMap
public import Bost.KK.Category
public import Bost.KK.Induction
public import Bost.Analytic.IdempotentKZero
public import Bost.Analytic.NonUnitalKFunctoriality

@[expose] public noncomputable section

attribute [local irreducible] HomotopyGroup.commGroup

open CategoryTheory MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function
  TopologicalSpace
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace CStarAlgebra
  Topology ZeroAtInfty

namespace Bost.Criterion.Haar.Green

open LocallyCompact Analytic KK Statement

universe u v w

section Trivial

variable (A : Type w) [NonUnitalCStarAlgebra A]

def trivialAction : IsometricAction ℂ PUnit.{1} A where
  toMonoidHom := 1
  norm_toMonoidHom _ _ := rfl
  smul_toMonoidHom _ _ _ := rfl

instance : (trivialAction A).PreservesStar where
  map_star _ _ := rfl

instance : (trivialAction A).StronglyContinuous :=
  ⟨fun _ => continuous_const⟩

variable [SeparableSpace A]

def trivialObj : Obj.{w} ℂ PUnit.{1} where
  alg := GAlgebra.ofCStar A (trivialAction A)
  admissible := GAlgebra.ofCStar_admissible _ _
  continuous := inferInstanceAs (trivialAction A).StronglyContinuous

instance : SeparableSpace (trivialObj A).alg.carrier :=
  inferInstanceAs (SeparableSpace A)

variable {A} {B : Type w} [NonUnitalCStarAlgebra B] [SeparableSpace B]

def trivialHom (f : A →⋆ₙₐ[ℂ] B) : EquivHom (trivialObj A) (trivialObj B) :=
  ⟨f, fun _ _ => rfl⟩

abbrev TrivialCrossed (A : Type w) [NonUnitalCStarAlgebra A] [SeparableSpace A] : Type w :=
  GAlgebra.Crossed (Measure.count : Measure PUnit.{1}) (trivialObj A).alg

def singleElement (a : A) : TrivialCrossed A :=
  HaarCrossedProduct.ofIntegrable (α := (trivialObj A).alg.action)
    (μ := (Measure.count : Measure PUnit.{1})) (fun _ => (a : (trivialObj A).alg.carrier))
    (integrable_const _)

def crossedValue (f : TrivialCrossed A) : A := (f : PUnit.{1} → (trivialObj A).alg.carrier) PUnit.unit

theorem crossedValue_single (a : A) : crossedValue (singleElement a) = a :=
  ae_count_iff.mp (HaarCrossedProduct.coe_ofIntegrable (α := (trivialObj A).alg.action)
    (μ := (Measure.count : Measure PUnit.{1})) (fun _ => (a : (trivialObj A).alg.carrier))
    (integrable_const _)) PUnit.unit

theorem trivialCrossed_ext {f g : TrivialCrossed A} (h : crossedValue f = crossedValue g) : f = g :=
  HaarCrossedProduct.ext (ae_count_iff.mpr fun x => by
    cases x
    exact h)

theorem norm_trivialCrossed (f : TrivialCrossed A) : ‖f‖ = ‖crossedValue f‖ := by
  rw [HaarCrossedProduct.norm_eq, integral_count, Fintype.sum_unique]
  rfl

theorem crossedValue_smul (r : ℂ) (f : TrivialCrossed A) :
    crossedValue (r • f) = r • crossedValue f :=
  ae_count_iff.mp (HaarCrossedProduct.coe_smul r f) PUnit.unit

theorem crossedValue_zero : crossedValue (0 : TrivialCrossed A) = 0 :=
  ae_count_iff.mp (HaarCrossedProduct.coe_zero (α := (trivialObj A).alg.action)
    (μ := (Measure.count : Measure PUnit.{1}))) PUnit.unit

theorem crossedValue_add (f g : TrivialCrossed A) :
    crossedValue (f + g) = crossedValue f + crossedValue g :=
  ae_count_iff.mp (HaarCrossedProduct.coe_add f g) PUnit.unit

theorem crossedValue_mul (f g : TrivialCrossed A) :
    crossedValue (f * g) = crossedValue f * crossedValue g := by
  refine (ae_count_iff.mp (HaarCrossedProduct.coe_mul f g) PUnit.unit).trans ?_
  unfold twistedConvolution
  rw [integral_count, Fintype.sum_unique]
  rfl

def singleHom : A →ₙₐ[ℂ] TrivialCrossed A where
  toFun := singleElement
  map_smul' r a := trivialCrossed_ext (by
    rw [crossedValue_single, MonoidHom.id_apply, crossedValue_smul, crossedValue_single])
  map_zero' := trivialCrossed_ext (by rw [crossedValue_single, crossedValue_zero])
  map_add' a b := trivialCrossed_ext (by
    rw [crossedValue_single, crossedValue_add, crossedValue_single, crossedValue_single])
  map_mul' a b := trivialCrossed_ext (by
    rw [crossedValue_single, crossedValue_mul, crossedValue_single, crossedValue_single])

def evaluationHom : TrivialCrossed A →ₙₐ[ℂ] A where
  toFun := crossedValue
  map_smul' := crossedValue_smul
  map_zero' := crossedValue_zero
  map_add' := crossedValue_add
  map_mul' := crossedValue_mul

end Trivial

end Bost.Criterion.Haar.Green
