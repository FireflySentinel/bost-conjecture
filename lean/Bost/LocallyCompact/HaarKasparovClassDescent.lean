module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarKasparovHomotopyDescent
public import Bost.LocallyCompact.KasparovHomotopyClasses

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace

namespace Bost.Analytic

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B)

open LocallyCompact

variable [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


local instance cstarRing_starSubalgebra {D : Type*} [NonUnitalCStarAlgebra D]
    (S : NonUnitalStarSubalgebra ℂ D) : CStarRing ↥S :=
  ⟨fun x => CStarRing.norm_mul_self_le x.val⟩

local notation "αᵣ" => IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1})
  (A := ↥(UniversalReducedHaarCrossedProduct α μ))
local notation "βᵣ" => IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1})
  (A := ↥(UniversalReducedHaarCrossedProduct β μ))


def haarUniversalRegularDescentClasses :
    ContinuousKasparovHomotopyClasses α β → KasparovHomotopyClasses (αᵣ) (βᵣ) :=
  Quotient.map' (fun c => c.haarUniversalRegularDescendedCycle μ) (by
    intro c d h
    change Relation.EqvGen (fun c d => Nonempty (ContinuousKasparovHomotopy c d)) c d at h
    change Relation.EqvGen (fun c d => Nonempty (KasparovHomotopy c d))
      (c.haarUniversalRegularDescendedCycle μ) (d.haarUniversalRegularDescendedCycle μ)
    induction h with
    | rel _ _ h =>
        exact Relation.EqvGen.rel _ _ ⟨h.some.haarUniversalRegularDescendedHomotopy μ⟩
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih')

theorem haarUniversalRegularDescentClasses_mk (c : ContinuousKasparovCycle α β) :
    haarUniversalRegularDescentClasses α β μ (Quotient.mk _ c) =
      Quotient.mk _ (c.haarUniversalRegularDescendedCycle μ) := rfl

end Bost.Analytic
