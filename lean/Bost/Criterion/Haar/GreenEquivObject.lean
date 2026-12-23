module

public import Bost.Criterion.Haar.CompactGreenJulg
public import Bost.Criterion.Haar.ReducedLift

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar.Green

open LocallyCompact Analytic KK Statement

universe u v u' v' w

def kFunctorObjEquiv [BottData ℂ] [NeZero (BottData.d ℂ)] (C : BanachAlgebraObject.{w} ℂ) :
    (BanachAlgebraObject.kFunctor.{w} 0).obj C ≃+ NonUnitalK ℂ (I := C.A) 0 :=
  AddEquiv.refl _

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor

theorem reducedLift_obj_eq
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ]
    [LocallyCompactSpace Γ] [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ρ : Measure Γ)
    [IsHaarMeasure ρ] [InnerRegular ρ] [SFinite ρ] [BottData ℂ] [NeZero (BottData.d ℂ)]
    [NeZero (BottData.c ℂ)] (X : Obj.{u} ℂ Γ) :
    (reducedLift.{u, v} ρ 0).obj X =
      (BanachAlgebraObject.kFunctor.{max u v} 0).obj (reducedAlgebra.{u, v} ρ X) :=
  rfl

def reducedObjectEquiv
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ]
    [LocallyCompactSpace Γ] [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ρ : Measure Γ)
    [IsHaarMeasure ρ] [InnerRegular ρ] [SFinite ρ] [BottData ℂ] [NeZero (BottData.d ℂ)]
    [NeZero (BottData.c ℂ)] (X : Obj.{u} ℂ Γ) :
    (reducedLift.{u, v} ρ 0).obj X ≃+ NonUnitalK ℂ (I := (reducedAlgebra.{u, v} ρ X).A) 0 :=
  kFunctorObjEquiv.{max u v} (reducedAlgebra.{u, v} ρ X)

def liftReducedEquiv
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ]
    [LocallyCompactSpace Γ] [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    (ρ : Measure Γ) [IsHaarMeasure ρ] [IsProbabilityMeasure ρ] [InnerRegular ρ] [SFinite ρ] (X : Obj.{u} ℂ Γ)
    {Γ' : Type v'} [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
    [SecondCountableTopology Γ'] [LocallyCompactSpace Γ'] [T2Space Γ'] [MeasurableSpace Γ']
    [BorelSpace Γ'] (ρ' : Measure Γ') [IsHaarMeasure ρ'] [InnerRegular ρ'] [SFinite ρ']
    (Y : Obj.{u'} ℂ Γ') [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    (k : NonUnitalK ℂ (I := (reducedAlgebra.{u, v} ρ X).A) 0 ≃+
      NonUnitalK ℂ (I := (reducedAlgebra.{u', v'} ρ' Y).A) 0) :
    (lift.{u, v} (𝕜 := ℂ) ρ 0).obj X ≃+ (reducedLift.{u', v'} ρ' 0).obj Y :=
  (AddEquiv.ofBijective ((reducedComparisonNat.{u, v} ρ 0).app X).hom
    (compactComparison_bijective.{u, v} ρ X 0)).trans
    ((reducedObjectEquiv.{u, v} ρ X).trans (k.trans (reducedObjectEquiv.{u', v'} ρ' Y).symm))

theorem liftReducedEquiv_apply
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ]
    [LocallyCompactSpace Γ] [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    (ρ : Measure Γ) [IsHaarMeasure ρ] [IsProbabilityMeasure ρ] [InnerRegular ρ] [SFinite ρ] (X : Obj.{u} ℂ Γ)
    {Γ' : Type v'} [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
    [SecondCountableTopology Γ'] [LocallyCompactSpace Γ'] [T2Space Γ'] [MeasurableSpace Γ']
    [BorelSpace Γ'] (ρ' : Measure Γ') [IsHaarMeasure ρ'] [InnerRegular ρ'] [SFinite ρ']
    (Y : Obj.{u'} ℂ Γ') [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    (k : NonUnitalK ℂ (I := (reducedAlgebra.{u, v} ρ X).A) 0 ≃+
      NonUnitalK ℂ (I := (reducedAlgebra.{u', v'} ρ' Y).A) 0)
    (x : (lift.{u, v} (𝕜 := ℂ) ρ 0).obj X) :
    liftReducedEquiv.{u, v, u', v'} ρ X ρ' Y k x =
      (reducedObjectEquiv.{u', v'} ρ' Y).symm
        (k (reducedObjectEquiv.{u, v} ρ X ((reducedComparisonNat.{u, v} ρ 0).app X x))) :=
  rfl

end Bost.Criterion.Haar.Green
