module

public import Bost.Criterion.Haar.GreenEquivObject
public import Bost.Criterion.Haar.GreenCornerSub

@[expose] public noncomputable section

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.Analytic.nonUnitalKComparisonMap

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar.Green

open LocallyCompact Analytic KK Statement

universe u v w

def subObject {E : Type w} [NonUnitalCStarAlgebra E] (S : NonUnitalStarSubalgebra ℂ E)
    (hS : IsClosed (S : Set E)) : BanachAlgebraObject.{w} ℂ :=
  letI := closedSubalgebraCStar S hS
  { A := ↥S }

def subObjectEquiv [BottData ℂ] [NeZero (BottData.d ℂ)] {E : Type w} [NonUnitalCStarAlgebra E]
    (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E)) :
    (BanachAlgebraObject.kFunctor.{w} 0).obj (subObject S hS) ≃+ SubK S hS :=
  kFunctorObjEquiv.{w} (subObject S hS)

theorem reducedAlgebra_eq_subObject
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ]
    [LocallyCompactSpace Γ] [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ρ : Measure Γ)
    [IsHaarMeasure ρ] [InnerRegular ρ] [SFinite ρ] (X : Obj.{u} ℂ Γ) :
    reducedAlgebra.{u, v} ρ X =
      subObject.{max u v} (UniversalReducedHaarCrossedProduct X.alg.action ρ) isClosed_closure :=
  rfl

def kFunctorCongr [BottData ℂ] [NeZero (BottData.d ℂ)] {C C' : BanachAlgebraObject.{w} ℂ} (h : C = C') :
    (BanachAlgebraObject.kFunctor.{w} 0).obj C ≃+ (BanachAlgebraObject.kFunctor.{w} 0).obj C' :=
  h ▸ AddEquiv.refl _

def reducedSubEquiv
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ]
    [LocallyCompactSpace Γ] [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ρ : Measure Γ)
    [IsHaarMeasure ρ] [InnerRegular ρ] [SFinite ρ] [BottData ℂ] [NeZero (BottData.d ℂ)]
    [NeZero (BottData.c ℂ)] (X : Obj.{u} ℂ Γ) :
    letI := subKGroup.{max u v} (UniversalReducedHaarCrossedProduct X.alg.action ρ) isClosed_closure
    (reducedLift.{u, v} ρ 0).obj X ≃+
      SubK.{max u v} (UniversalReducedHaarCrossedProduct X.alg.action ρ) isClosed_closure :=
  letI := subKGroup.{max u v} (UniversalReducedHaarCrossedProduct X.alg.action ρ) isClosed_closure
  ((reducedObjectEquiv.{u, v} ρ X).trans
    (kFunctorObjEquiv.{max u v} (reducedAlgebra.{u, v} ρ X)).symm).trans
    ((kFunctorCongr.{max u v} (reducedAlgebra_eq_subObject.{u, v} ρ X)).trans
      (subObjectEquiv.{max u v} (UniversalReducedHaarCrossedProduct X.alg.action ρ) isClosed_closure))

end Bost.Criterion.Haar.Green
