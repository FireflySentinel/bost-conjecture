module

public import Bost.Criterion.Haar.GreenCornerEquiv
public import Bost.Criterion.Haar.GreenInducedEquiv
public import Bost.Criterion.Haar.GreenBaseModel
public import Bost.Criterion.Haar.GreenModel

@[expose] public noncomputable section

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor

open CategoryTheory MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [hL : IsClosed (L : Set G)] [CompactSpace L]

section Subalgebra

universe w

variable {C : Type w} [NonUnitalCStarAlgebra C] (S : NonUnitalStarSubalgebra ℂ C)
  (hS : IsClosed (S : Set C))

def toClosedSubHom :
    letI := closedSubalgebraCStar S hS
    ↥S →⋆ₙₐ[ℂ] ClosedSub S hS :=
  letI := closedSubalgebraCStar S hS
  {
    toFun := fun x => ClosedSub.mk x.val x.property
    map_smul' := fun _ _ => ClosedSub.ext rfl
    map_zero' := ClosedSub.ext rfl
    map_add' := fun _ _ => ClosedSub.ext rfl
    map_mul' := fun _ _ => ClosedSub.ext rfl
    map_star' := fun _ => ClosedSub.ext rfl }

theorem toClosedSubHom_bijective : Bijective (toClosedSubHom S hS) :=
  ⟨fun _ _ h => Subtype.ext (congrArg ClosedSub.val h),
    fun y => ⟨⟨y.val, y.mem⟩, ClosedSub.ext rfl⟩⟩

def toClosedSubK [BottData ℂ] [NeZero (BottData.d ℂ)] :=
  letI := closedSubalgebraCStar S hS
  starHomKEquiv (toClosedSubHom S hS) (toClosedSubHom_bijective S hS)

end Subalgebra

section Composite

universe w

variable {C : Type w} [NonUnitalCStarAlgebra C] {C' : Type w} [NonUnitalCStarAlgebra C']
  {C'' : Type w} [NonUnitalCStarAlgebra C'']
  {Λ : Type w} [NonUnitalCStarAlgebra Λ] {S : NonUnitalStarSubalgebra ℂ C} {hS : IsClosed (S : Set C)}
  {T : NonUnitalStarSubalgebra ℂ C'} {hT : IsClosed (T : Set C')}
  {U : NonUnitalStarSubalgebra ℂ C''} {hU : IsClosed (U : Set C'')}
  [BottData ℂ] [NeZero (BottData.d ℂ)]

def compositeK (c : NonUnitalK ℂ (I := ClosedSub S hS) 0 ≃+ NonUnitalK ℂ (I := Λ) 0)
    (d : NonUnitalK ℂ (I := ClosedSub T hT) 0 ≃+ NonUnitalK ℂ (I := Λ) 0)
    (m : ClosedSub U hU →⋆ₙₐ[ℂ] ClosedSub T hT) (hm : Bijective m) :=
  (toClosedSubK S hS).trans (c.trans (d.symm.trans
    ((starHomKEquiv m hm).symm.trans (toClosedSubK U hU).symm)))

end Composite

local instance greenKCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance greenKLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

variable {D : Type (max u v)} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
  [β.StronglyContinuous]

local notation "π" => faithfulCoefficientRepresentation D

local instance greenKBaseCStar : NonUnitalCStarAlgebra (UniversalReducedHaarCrossedProduct β ν) :=
  universalReducedHaarCStarAlgebra β ν

local instance greenKInducedCStar :
    NonUnitalCStarAlgebra (UniversalReducedHaarCrossedProduct (inducedAction L β) μ) :=
  universalReducedHaarCStarAlgebra (inducedAction L β) μ

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

def baseModelKOf :=
  toClosedSubK.{max u v} (baseAlgebra L ν β π) (isClosed_baseAlgebra L ν β π)

def univModelKOf :=
  toClosedSubK.{max u v} (universalSubalgebra μ (inducedAction L β))
    (isClosed_universalSubalgebra μ (inducedAction L β))

def inducedModelKOf :=
  starHomKEquiv (inducedModel.{u, v} μ L β) (inducedModel_bijective.{u, v} μ L β)

variable [NeZero (BottData.c ℂ)] [SeparableSpace D] [SeparableSpace (Induced L β)]

def greenKOf :=
  compositeK (baseCornerK.{u, v} μ L ν β π) (inducedCornerK.{u, v} μ L ν β π)
    (inducedModel.{u, v} μ L β) (inducedModel_bijective.{u, v} μ L β)

end Bost.Criterion.Haar.Green
