module

public import Bost.KK.ScalarIndex.Object
public import Bost.KK.ScalarIndex.RelativeClasses

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped unitInterval

namespace Bost.KK.ScalarIndex

open Analytic Statement _root_.Bost.KK.Group

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] [SeparableSpace B]

local notation "S" => scalarObj 𝕜 G
local notation "X" => trivialCoeffObj (𝕜 := 𝕜) (G := G) B
local notation "τ" => (IsometricAction.trivial : IsometricAction 𝕜 G 𝕜)
local notation "β" => (IsometricAction.trivial : IsometricAction 𝕜 G B)

local instance scalarClassesAddCommGroup' : AddCommGroup (ContinuousKasparovHomotopyClasses.{0,v,0,u,u} τ β) := _root_.Bost.KK.Group.instAddCommGroup τ β

abbrev scalarPullbackCycle (c : ContinuousKasparovCycle.{v,0,0,u,u} τ β) : (scalarObj.{u,v} 𝕜 G).Cycle X :=
  c.homPullback (scalarDown.{u,v} 𝕜 G) (fun _ => le_rfl) (fun _ _ => rfl)

def scalarPullbackHomotopy {c d : ContinuousKasparovCycle.{v,0,0,u,u} τ β} (h : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (scalarPullbackCycle B c) (scalarPullbackCycle B d) where
  pathCycle := h.pathCycle.homPullback (scalarDown.{u,v} 𝕜 G) (fun _ => le_rfl) (fun _ _ => rfl)
  start :=
    { map := h.start.map
      dense := h.start.dense
      right := h.start.right
      inner := h.start.inner
      action := h.start.action
      grading := h.start.grading
      representation := fun a x => h.start.representation (scalarDown 𝕜 G a) x
      operator := h.start.operator }
  finish :=
    { map := h.finish.map
      dense := h.finish.dense
      right := h.finish.right
      inner := h.finish.inner
      action := h.finish.action
      grading := h.finish.grading
      representation := fun a x => h.finish.representation (scalarDown 𝕜 G a) x
      operator := h.finish.operator }

theorem scalarPullbackCongr {c d : ContinuousKasparovCycle.{v,0,0,u,u} τ β} (h : (continuousKasparovHomotopySetoid τ β).r c d) :
    cls (scalarPullbackCycle B c) = cls (scalarPullbackCycle B d) := by
  induction h with
  | rel c d h => exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨scalarPullbackHomotopy B h.some⟩)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

def scalarPullbackClasses : ContinuousKasparovHomotopyClasses.{0,v,0,u,u} τ β →+ (scalarObj.{u,v} 𝕜 G ⟶ X) where
  toFun := Quotient.lift (fun c => cls (scalarPullbackCycle B c)) (fun _ _ h => scalarPullbackCongr B h)
  map_zero' := rfl
  map_add' x y := by
    obtain ⟨c,rfl⟩ := Quotient.exists_rep x
    obtain ⟨d,rfl⟩ := Quotient.exists_rep y
    change cls (scalarPullbackCycle B (sumCycleC c d)) = cls (scalarPullbackCycle B c) + cls (scalarPullbackCycle B d)
    rw [cls_add_cls]
    rfl

end Bost.KK.ScalarIndex
