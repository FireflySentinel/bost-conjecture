module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarKasparovCanonicalDescent
public import Bost.LocallyCompact.HaarKasparovReducedFiberData
public import Bost.LocallyCompact.HaarReducedPathEquiv
public import Bost.Analytic.SeparablePathCoefficients

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped unitInterval Bost.LocallyCompact

namespace Bost.Analytic.KasparovFiberEvaluation

open LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    {P : ContinuousKasparovCycle α (sectionAction (J := I) β)} [P.E.StronglyContinuous]
    [NormedSpace ℝ P.E.hilbert.V] [IsScalarTower ℝ ℂ P.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (hP : Continuous fun g : G => P.E.translate g P.operator)

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


attribute [local instance] reducedFiberPathOrder reducedFiberPathStarOrder
attribute [local instance] reducedFiberSourceCStar reducedFiberTargetCStar
local instance : SeparableSpace C(I, B) := separableSpace_pathCoefficients
attribute [local instance] ContinuousKasparovCycle.cstarRing_starSubalgebra

local notation "Aᵣ" => UniversalReducedHaarCrossedProduct α μ
local notation "Bᵣ" => UniversalReducedHaarCrossedProduct β μ

local instance : ContinuousStar ↥(Bᵣ) := continuousStar_universalReducedHaarCrossedProduct β μ

set_option backward.isDefEq.respectTransparency false

def canonicalDescendedPathCycle :
    KasparovCycle (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := ↥(Aᵣ)))
      (sectionAction (J := I) (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := ↥(Bᵣ)))) :=
  let P₀ := P.haarUniversalOrdinaryKasparovCycle μ hP
  let ϑ := reducedHaarPathEquiv β μ
  let δ := sectionAction (J := I) (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := ↥(Bᵣ)))
  KasparovCycle.changeCoefficients (δ := δ) ϑ (fun _ _ => by ext t; rfl) P₀

omit [PartialOrder B] [StarOrderedRing B] in
theorem canonicalDescendedPathCycle_eq_changeCoefficients :
    canonicalDescendedPathCycle (P := P) μ hP = KasparovCycle.changeCoefficients (reducedHaarPathEquiv β μ)
      (fun _ _ => by ext t; rfl) (P.haarUniversalOrdinaryKasparovCycle μ hP) :=
  rfl

end Bost.Analytic.KasparovFiberEvaluation
