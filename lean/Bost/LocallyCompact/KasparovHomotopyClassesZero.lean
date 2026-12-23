module

public import Bost.LocallyCompact.KasparovHomotopyClassesAddLaws
public import Bost.LocallyCompact.KasparovZeroCycle

@[expose] public section

noncomputable section
open TopologicalSpace

namespace Bost.Analytic

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B)
    [α.StronglyContinuous] [β.StronglyContinuous]

instance : Zero (ContinuousKasparovHomotopyClasses α β) where
  zero := Quotient.mk (continuousKasparovHomotopySetoid α β) (ContinuousKasparovCycle.zeroCycle α β)

theorem diagonalSum_zero (x : ContinuousKasparovHomotopyClasses α β) : x+0=x :=
  Quotient.inductionOn x fun c => by
    change Quotient.mk (continuousKasparovHomotopySetoid α β)
      (c.diagonalCycle (ContinuousKasparovCycle.zeroCycle α β)) =
      Quotient.mk (continuousKasparovHomotopySetoid α β) c
    apply Quotient.sound
    exact Relation.EqvGen.rel _ _ ⟨(KasparovCycleEquiv.diagonalZero c.toKasparovCycle).continuousHomotopy⟩

instance : AddCommMonoid (ContinuousKasparovHomotopyClasses α β) where
  add := ContinuousKasparovHomotopyClasses.diagonalSum α β
  add_assoc := add_assoc
  add_comm := add_comm
  zero := 0
  add_zero := diagonalSum_zero α β
  zero_add x := (add_comm 0 x).trans (diagonalSum_zero α β x)
  nsmul := nsmulRec

end Bost.Analytic
