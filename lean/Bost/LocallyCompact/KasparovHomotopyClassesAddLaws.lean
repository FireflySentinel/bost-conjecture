module

public import Bost.LocallyCompact.KasparovHomotopyClassesAddition
public import Bost.LocallyCompact.KasparovCycleEquiv

@[expose] public section

noncomputable section
open TopologicalSpace

namespace Bost.Analytic

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [SeparableSpace B] (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B)

instance : AddCommSemigroup (ContinuousKasparovHomotopyClasses α β) where
  add := ContinuousKasparovHomotopyClasses.diagonalSum α β
  add_assoc x y z := Quotient.inductionOn₃ x y z (fun c d e => by
    change Quotient.mk (continuousKasparovHomotopySetoid α β) ((c.diagonalCycle d).diagonalCycle e) =
      Quotient.mk (continuousKasparovHomotopySetoid α β) (c.diagonalCycle (d.diagonalCycle e))
    apply Quotient.sound
    exact Relation.EqvGen.rel _ _
      ⟨(KasparovCycleEquiv.diagonalAssoc c.toKasparovCycle d.toKasparovCycle e.toKasparovCycle).continuousHomotopy⟩)
  add_comm x y := Quotient.inductionOn₂ x y (fun c d => by
    change Quotient.mk (continuousKasparovHomotopySetoid α β) (c.diagonalCycle d) =
      Quotient.mk (continuousKasparovHomotopySetoid α β) (d.diagonalCycle c)
    apply Quotient.sound
    exact Relation.EqvGen.rel _ _
      ⟨(KasparovCycleEquiv.diagonalSwap c.toKasparovCycle d.toKasparovCycle).continuousHomotopy⟩)

end Bost.Analytic
