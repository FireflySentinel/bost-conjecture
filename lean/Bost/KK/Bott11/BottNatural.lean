module

public import Bost.KK.Bott11.BottPushDense
public import Bost.KK.BottNaturalityBridge
public import Bost.KK.Descent.SourceClass
public import Bost.KK.Descent.Push

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap Set

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence BottScalarCycle BottTensor Criterion.Universal

universe u v

set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G]

local instance naturalFact (X : Obj.{u} ℝ G) : Fact (IsCStar ℝ (planeObj X).alg.carrier) :=
  ⟨(planeObj X).admissible.2.1⟩

variable {X Y : Obj.{u} ℝ G} (f : EquivHom X Y) [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G]

def bottComparison : PushComparison (bottCycle X)
    ((bottCycle Y).homPullback f.toHom f.norm_le f.equivariant) (planeHom f) where
  T := bottPush f
  inner x y b b' := by
    change (bottHilbert Y).inner ((bottHilbert Y).right b (pushTensor f x))
        ((bottHilbert Y).right b' (pushTensor f y)) =
      star b * ((planeHom f).toHom ((bottHilbert X).inner x y) * b')
    rw [(bottHilbert Y).inner_right_left, (bottHilbert Y).inner_right,
      show (bottHilbert Y).inner (pushTensor f x) (pushTensor f y) =
        (planeHom f).toHom ((bottHilbert X).inner x y) from
          coeffMap_inner Plane2 (planeHom f).toHom (planeHom f).norm_le x y]
  rep a x b := by
    change (lift Y (aOp Y (f.toHom a))).val ((bottHilbert Y).right b (pushTensor f x)) =
      (bottHilbert Y).right b (pushTensor f ((lift X (aOp X a)).val x))
    rw [((bottHilbert Y).isAdjoint_star (lift Y (aOp Y (f.toHom a)))).rightLinear]
    exact congrArg _ (pushTensor_const f a x)
  grading x b := by
    change (amp Y gradingMatrix).val ((bottHilbert Y).right b (pushTensor f x)) =
      (bottHilbert Y).right b (pushTensor f ((amp X gradingMatrix).val x))
    rw [((bottHilbert Y).isAdjoint_star (amp Y gradingMatrix)).rightLinear]
    exact congrArg _ (pushTensor_amp f gradingMatrix x)
  act k x b := by
    change (bottModule Y).act k ((bottHilbert Y).right b (pushTensor f x)) =
      (bottHilbert Y).right ((planeObj Y).alg.action k b)
        (pushTensor f ((bottModule X).act k x))
    rw [(bottModule Y).act_right]
    exact congrArg _ (pushTensor_action f k x)
  operator x b := by
    change (bottOperator Y).val ((bottHilbert Y).right b (pushTensor f x)) =
      (bottHilbert Y).right b (pushTensor f ((bottOperator X).val x))
    rw [((bottHilbert Y).isAdjoint_star (bottOperator Y)).rightLinear]
    exact congrArg _ (pushTensor_operator f x)
  rep_mem a y := rep_mem_bottPush f a y

theorem bottClass_natural : ofHom f ≫ bottClass Y = bottClass X ≫ ofHom (planeHom f) := by
  have hx : star (bottCycle X).operator = (bottCycle X).operator := star_bottOperator X
  have hy : star (bottCycle Y).operator = (bottCycle Y).operator := star_bottOperator Y
  obtain ⟨d, hd, ⟨w⟩⟩ := exists_push (bottCycle X) hx (planeHom f)
  change ofHom f ≫ cls (bottCycle Y) = cls (bottCycle X) ≫ ofHom (planeHom f)
  rw [← hd, ofHom_comp_cls_pullback f _ hy (essential_bottCycle Y)]
  exact (bottComparison f).class_eq w (essential_bottCycle X) hx hy fun a =>
    congrArg Subtype.val (bottOperator_aOp Y (f.toHom a))

end Bost.KK.Bott11
