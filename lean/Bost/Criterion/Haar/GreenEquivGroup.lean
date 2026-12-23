module

public import Bost.Criterion.Haar.GreenEquivK

@[expose] public noncomputable section

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

open CategoryTheory MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v w

def kStructureCongr [BottData ℂ] [NeZero (BottData.d ℂ)] (X : Type w)
    (i j : NonUnitalCStarAlgebra X) (h : i = j) :
    (letI := i;
      NonUnitalK ℂ (I := X) 0) ≃+
    (letI := j;
      NonUnitalK ℂ (I := X) 0) := by
  subst h
  exact AddEquiv.refl _

theorem baseStructure_eq {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L]
    [LocallyCompactSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsHaarMeasure ν] [InnerRegular ν] [IsProbabilityMeasure ν]
    {D : Type (max u v)} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
    [β.StronglyContinuous] :
    universalReducedHaarCStarAlgebra β ν =
      closedSubalgebraCStar (baseAlgebra L ν β (faithfulCoefficientRepresentation D))
        (isClosed_baseAlgebra L ν β (faithfulCoefficientRepresentation D)) :=
  rfl

theorem targetStructure_eq {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [LocallyCompactSpace Γ] [T2Space Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ]
    [BorelSpace Γ] (ρ : Measure Γ) [IsHaarMeasure ρ] [InnerRegular ρ] {E : Type w}
    [NonUnitalCStarAlgebra E] (α : IsometricAction ℂ Γ E) [α.PreservesStar]
    [α.StronglyContinuous] :
    universalReducedHaarCStarAlgebra α ρ =
      closedSubalgebraCStar (universalSubalgebra ρ α) (isClosed_universalSubalgebra ρ α) :=
  rfl

def greenK {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] (L : Subgroup G)
    [IsClosed (L : Set G)] [CompactSpace L] [LocallyCompactSpace L] [SecondCountableTopology L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [InnerRegular ν] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    {D : Type (max u v)} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
    [β.StronglyContinuous] [SeparableSpace D] [SeparableSpace (Induced L β)] :=
  (kStructureCongr.{max u v} _ _ _ (baseStructure_eq.{u, v} L ν β)).trans
    ((greenKOf.{u, v} μ L ν β).trans
      (kStructureCongr.{max u v} _ _ _
        (targetStructure_eq.{v, max u v} μ (inducedAction L β))).symm)

end Bost.Criterion.Haar.Green
