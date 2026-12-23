module

public import Bost.Criterion.Haar.CompactGreenJulg
public import Bost.Criterion.Haar.ReducedLift

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

section Object

universe w z

variable {Γ : Type z} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
  [T2Space Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ρ : Measure Γ)
  [IsHaarMeasure ρ] [InnerRegular ρ] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
  (X : Obj.{w} ℂ Γ)

local instance objectReducedCStar :
    NonUnitalCStarAlgebra (UniversalReducedHaarCrossedProduct X.alg.action ρ) :=
  universalReducedHaarCStarAlgebra X.alg.action ρ

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK in
def reducedObjectEquiv : (reducedLift.{w, z} ρ 0).obj X ≃+
    NonUnitalK ℂ (I := UniversalReducedHaarCrossedProduct X.alg.action ρ) 0 :=
  AddEquiv.refl (NonUnitalK ℂ (I := UniversalReducedHaarCrossedProduct X.alg.action ρ) 0)

end Object

end Bost.Criterion.Haar.Green
