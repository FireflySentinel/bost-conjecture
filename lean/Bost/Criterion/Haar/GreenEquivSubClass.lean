module

public import Bost.Criterion.Haar.GreenEquivSub

@[expose] public noncomputable section

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.Analytic.nonUnitalKComparisonMap
  Bost.Analytic.idealIdempotentKZero

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar.Green

open LocallyCompact Analytic KK Statement

universe u v w

def objClass [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    (C : BanachAlgebraObject.{w} ℂ) (a : C.A) (ha : a * a = a) :
    (BanachAlgebraObject.kFunctor.{w} 0).obj C :=
  (kFunctorObjEquiv.{w} C).symm (idealIdempotentKZero (𝕜 := ℂ) a ha)

theorem subObject_class [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    {E : Type w} [NonUnitalCStarAlgebra E] (S : NonUnitalStarSubalgebra ℂ E)
    (hS : IsClosed (S : Set E)) (q : ↥S) (hq : q * q = q) :
    subObjectEquiv S hS (objClass (subObject S hS) q hq) = subKClass S hS q hq :=
  (AddEquiv.apply_symm_apply (kFunctorObjEquiv (subObject S hS)) _).trans rfl

theorem kFunctorCongr_class [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    {C C' : BanachAlgebraObject.{w} ℂ} (h : C = C') (a : C.A) (a' : C'.A) (haa : HEq a a')
    (ha : a * a = a) (ha' : a' * a' = a') :
    kFunctorCongr h (objClass C a ha) = objClass C' a' ha' := by
  subst h
  cases haa
  show kFunctorCongr rfl _ = _
  rfl

def reducedIdemClass {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [SecondCountableTopology Γ] [LocallyCompactSpace Γ] [T2Space Γ] [MeasurableSpace Γ]
    [BorelSpace Γ] (ρ : Measure Γ) [IsHaarMeasure ρ] [InnerRegular ρ] [BottData ℂ]
    [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] (B : Obj.{u} ℂ Γ)
    (p : UniversalReducedHaarCrossedProduct B.alg.action ρ) (hp : p * p = p) :
    (reducedLift.{u, v} ρ 0).obj B :=
  letI := subKGroup.{max u v} (UniversalReducedHaarCrossedProduct B.alg.action ρ) isClosed_closure
  (reducedSubEquiv.{u, v} ρ B).symm
    (subKClass (UniversalReducedHaarCrossedProduct B.alg.action ρ) isClosed_closure p hp)

theorem reducedSubEquiv_idemClass {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [SecondCountableTopology Γ] [LocallyCompactSpace Γ] [T2Space Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] (ρ : Measure Γ) [IsHaarMeasure ρ] [InnerRegular ρ]
    [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] (B : Obj.{u} ℂ Γ)
    (p : UniversalReducedHaarCrossedProduct B.alg.action ρ) (hp : p * p = p) :
    letI := subKGroup.{max u v} (UniversalReducedHaarCrossedProduct B.alg.action ρ)
      isClosed_closure
    reducedSubEquiv.{u, v} ρ B (reducedIdemClass.{u, v} ρ B p hp) =
      subKClass (UniversalReducedHaarCrossedProduct B.alg.action ρ) isClosed_closure p hp :=
  letI := subKGroup.{max u v} (UniversalReducedHaarCrossedProduct B.alg.action ρ) isClosed_closure
  AddEquiv.apply_symm_apply (reducedSubEquiv.{u, v} ρ B)
    (subKClass (UniversalReducedHaarCrossedProduct B.alg.action ρ) isClosed_closure p hp)

end Bost.Criterion.Haar.Green
