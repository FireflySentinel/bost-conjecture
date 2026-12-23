module

public import Bost.LocallyCompact.KasparovHomotopyClasses
public import Bost.LocallyCompact.KasparovDirectSumHomotopy

@[expose] public section

noncomputable section
open TopologicalSpace

namespace Bost.Analytic

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B)

variable [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]

theorem sumClass_left_congr (x y z : ContinuousKasparovCycle α β)
    (h : (continuousKasparovHomotopySetoid α β).r x y) :
    (continuousKasparovHomotopySetoid α β).r (x.diagonalCycle z) (y.diagonalCycle z) := by
  change Relation.EqvGen (fun a b => Nonempty (ContinuousKasparovHomotopy a b)) x y at h
  change Relation.EqvGen (fun a b => Nonempty (ContinuousKasparovHomotopy a b)) (x.diagonalCycle z) (y.diagonalCycle z)
  induction h with
  | rel _ _ h => exact Relation.EqvGen.rel _ _ ⟨h.some.diagonalHomotopy (ContinuousKasparovHomotopy.constantHomotopy z)⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

theorem sumClass_right_congr (x y z : ContinuousKasparovCycle α β)
    (h : (continuousKasparovHomotopySetoid α β).r x y) :
    (continuousKasparovHomotopySetoid α β).r (z.diagonalCycle x) (z.diagonalCycle y) := by
  change Relation.EqvGen (fun a b => Nonempty (ContinuousKasparovHomotopy a b)) x y at h
  change Relation.EqvGen (fun a b => Nonempty (ContinuousKasparovHomotopy a b)) (z.diagonalCycle x) (z.diagonalCycle y)
  induction h with
  | rel _ _ h => exact Relation.EqvGen.rel _ _ ⟨(ContinuousKasparovHomotopy.constantHomotopy z).diagonalHomotopy h.some⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

def ContinuousKasparovHomotopyClasses.diagonalSum : ContinuousKasparovHomotopyClasses α β →
    ContinuousKasparovHomotopyClasses α β → ContinuousKasparovHomotopyClasses α β :=
  Quotient.map₂ (fun c d => c.diagonalCycle d) (fun c c' h d d' k =>
    (continuousKasparovHomotopySetoid α β).iseqv.trans
      (sumClass_left_congr α β c c' d h) (sumClass_right_congr α β d d' c' k))

instance : Add (ContinuousKasparovHomotopyClasses α β) where
  add := ContinuousKasparovHomotopyClasses.diagonalSum α β

@[simp] theorem ContinuousKasparovHomotopyClasses.add_mk (c d : ContinuousKasparovCycle α β) :
    (Quotient.mk (continuousKasparovHomotopySetoid α β) c : ContinuousKasparovHomotopyClasses α β)+
       Quotient.mk (continuousKasparovHomotopySetoid α β) d =
       Quotient.mk (continuousKasparovHomotopySetoid α β) (c.diagonalCycle d) := rfl

end Bost.Analytic
