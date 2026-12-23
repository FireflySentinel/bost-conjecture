module

public import Bost.Analytic.KasparovOperatorRotation
public import Bost.LocallyCompact.KasparovDegenerateHomotopy
public import Bost.LocallyCompact.KasparovOppositeCycle
public import Bost.LocallyCompact.KasparovHomotopyClassesZero

@[expose] public section


noncomputable section
open TopologicalSpace
open scoped unitInterval

namespace Bost.Analytic

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [SeparableSpace B] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

namespace ContinuousKasparovHomotopy

def opposite {c d : ContinuousKasparovCycle α β} (h : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy c.opposite d.opposite where
  pathCycle := h.pathCycle.opposite
  start :=
    { map := h.start.map
      dense := h.start.dense
      right := h.start.right
      inner := h.start.inner
      action := h.start.action
      grading x := by
        change h.start.map (-h.pathCycle.grading.val x)=-c.grading.val (h.start.map x)
        rw [map_neg]
        exact congrArg Neg.neg (h.start.grading x)
      representation := h.start.representation
      operator x := by
        change h.start.map (-h.pathCycle.operator.val x)=-c.operator.val (h.start.map x)
        rw [map_neg]
        exact congrArg Neg.neg (h.start.operator x) }
  finish :=
    { map := h.finish.map
      dense := h.finish.dense
      right := h.finish.right
      inner := h.finish.inner
      action := h.finish.action
      grading x := by
        change h.finish.map (-h.pathCycle.grading.val x)=-d.grading.val (h.finish.map x)
        rw [map_neg]
        exact congrArg Neg.neg (h.finish.grading x)
      representation := h.finish.representation
      operator x := by
        change h.finish.map (-h.pathCycle.operator.val x)=-d.operator.val (h.finish.map x)
        rw [map_neg]
        exact congrArg Neg.neg (h.finish.operator x) }

end ContinuousKasparovHomotopy

namespace ContinuousKasparovCycle

variable (c : ContinuousKasparovCycle α β)

local notation "M" => c.E.hilbert
local notation "D" => c.diagonalCycle c.opposite
local notation "S" => Analytic.HilbertModule.swapAdjointable M
local notation "C₀" => Analytic.HilbertModule.directSumCoordinates M M


theorem exists_oppositeSumHomotopy_to_degenerate :
    ∃ e : ContinuousKasparovCycle α β,
      Nonempty (ContinuousKasparovHomotopy (D) e) ∧ e.toKasparovCycle.Degenerate := by
  let U : (D).E.hilbert.adjointable := (S)
  have hOdd : (D).grading*U=-(U*(D).grading) := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply (C₀).injective
    change (c.grading.val (C₀ x).2,-c.grading.val (C₀ x).1) =
      (-(-c.grading.val (C₀ x).2),-c.grading.val (C₀ x).1)
    rw [neg_neg]
  have hSelf : IsSelfAdjoint U := (M).swapAdjointable_star
  have hSq : U*U=1 := (M).swapAdjointable_square
  have hComm (a : A) : U.val*(D).representation a=(D).representation a*U.val := by
    apply ContinuousLinearMap.ext
    intro x
    exact (C₀).injective rfl
  have hEq (g : G) : (D).E.translateMap g U.val=U.val := by
    apply ContinuousLinearMap.ext
    intro x
    apply (C₀).injective
    change (c.E.act g (c.E.act g⁻¹ (C₀ x).2),c.E.act g (c.E.act g⁻¹ (C₀ x).1)) =
      ((C₀ x).2,(C₀ x).1)
    rw [c.E.act_inv,c.E.act_inv]
  have hAnti : (D).operator*U+U*(D).operator=0 := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply (C₀).injective
    change (c.operator.val (C₀ x).2+(-c.operator.val (C₀ x).2),
      (-c.operator.val (C₀ x).1)+c.operator.val (C₀ x).1)=(0,0)
    simp
  exact (D).exists_rotationHomotopy_to_degenerate U hOdd hSelf hSq hComm hEq hAnti

end ContinuousKasparovCycle

variable (α β) [α.StronglyContinuous] [β.StronglyContinuous]

omit [PartialOrder B] [StarOrderedRing B] [SeparableSpace B] [α.StronglyContinuous]
    [β.StronglyContinuous] in
theorem opposite_respects_homotopy (c d : ContinuousKasparovCycle α β)
    (h : (continuousKasparovHomotopySetoid α β).r c d) :
    (continuousKasparovHomotopySetoid α β).r c.opposite d.opposite := by
  change Relation.EqvGen (fun a b => Nonempty (ContinuousKasparovHomotopy a b)) c d at h
  induction h with
  | rel _ _ k => exact Relation.EqvGen.rel _ _ ⟨k.some.opposite⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

def ContinuousKasparovHomotopyClasses.opposite :
    ContinuousKasparovHomotopyClasses α β → ContinuousKasparovHomotopyClasses α β :=
  Quotient.map ContinuousKasparovCycle.opposite (opposite_respects_homotopy α β)

theorem ContinuousKasparovHomotopyClasses.add_opposite
    (x : ContinuousKasparovHomotopyClasses α β) :
    x+ContinuousKasparovHomotopyClasses.opposite α β x=0 :=
  Quotient.inductionOn x fun c => by
    change Quotient.mk (continuousKasparovHomotopySetoid α β) (c.diagonalCycle c.opposite) =
      Quotient.mk (continuousKasparovHomotopySetoid α β) (ContinuousKasparovCycle.zeroCycle α β)
    obtain ⟨e,⟨h⟩,he⟩ := c.exists_oppositeSumHomotopy_to_degenerate
    exact Quotient.sound (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ ⟨h⟩) (Relation.EqvGen.rel _ _ ⟨e.degenerateHomotopyZero he⟩))

instance : Neg (ContinuousKasparovHomotopyClasses α β) :=
  ⟨ContinuousKasparovHomotopyClasses.opposite α β⟩

instance : AddCommGroup (ContinuousKasparovHomotopyClasses α β) where
  neg_add_cancel x :=
    (add_comm (ContinuousKasparovHomotopyClasses.opposite α β x) x).trans
      (ContinuousKasparovHomotopyClasses.add_opposite α β x)
  zsmul := zsmulRec
  add_comm := add_comm

end Bost.Analytic
