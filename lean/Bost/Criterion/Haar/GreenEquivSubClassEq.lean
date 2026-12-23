module

public import Bost.Criterion.Haar.GreenEquivSubClass

@[expose] public noncomputable section

set_option allowUnsafeReducibility true

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar.Green

open LocallyCompact Analytic KK Statement

universe u v

section Proof

attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.Analytic.nonUnitalKComparisonMap
  Bost.Analytic.idealIdempotentKZero Bost.Criterion.Haar.Green.SubK
  Bost.Criterion.Haar.Green.subKGroup Bost.Criterion.Haar.Green.subKMap
  Bost.Criterion.Haar.Green.subKClass Bost.Criterion.Haar.Green.subCornerK
  Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

theorem kFunctorCongr_subObject_class [BottData ℂ] [NeZero (BottData.d ℂ)]
    [NeZero (BottData.c ℂ)] {E : Type u} [NonUnitalCStarAlgebra E]
    (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E))
    (C : BanachAlgebraObject.{u} ℂ) (h : C = subObject S hS) (a : C.A) (ha : a * a = a)
    (q : ↥S) (hq : q * q = q) (haq : HEq a q) :
    subObjectEquiv S hS (kFunctorCongr h (objClass C a ha)) = subKClass S hS q hq :=
  (congrArg (subObjectEquiv S hS)
    (kFunctorCongr_class h a q haq ha hq)).trans (subObject_class S hS q hq)

theorem reducedSubEquiv_objClass {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [SecondCountableTopology Γ] [LocallyCompactSpace Γ] [T2Space Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] (ρ : Measure Γ) [IsHaarMeasure ρ] [InnerRegular ρ]
    [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] (B : Obj.{u} ℂ Γ)
    (p : UniversalReducedHaarCrossedProduct B.alg.action ρ) (hp : p * p = p) :
    letI := subKGroup.{max u v} (UniversalReducedHaarCrossedProduct B.alg.action ρ)
      isClosed_closure
    reducedSubEquiv.{u, v} ρ B (objClass (reducedAlgebra.{u, v} ρ B) p hp) =
      subKClass (UniversalReducedHaarCrossedProduct B.alg.action ρ) isClosed_closure p hp := by
  let := subKGroup.{max u v} (UniversalReducedHaarCrossedProduct B.alg.action ρ) isClosed_closure
  have e : (kFunctorObjEquiv.{max u v} (reducedAlgebra.{u, v} ρ B)).symm
      (reducedObjectEquiv.{u, v} ρ B (objClass (reducedAlgebra.{u, v} ρ B) p hp)) =
        objClass (reducedAlgebra.{u, v} ρ B) p hp :=
    (kFunctorObjEquiv.{max u v} (reducedAlgebra.{u, v} ρ B)).symm_apply_apply _
  refine (congrArg (fun t => subObjectEquiv.{max u v}
    (UniversalReducedHaarCrossedProduct B.alg.action ρ) isClosed_closure
    (kFunctorCongr.{max u v} (reducedAlgebra_eq_subObject.{u, v} ρ B) t)) e).trans ?_
  exact kFunctorCongr_subObject_class.{max u v}
    (UniversalReducedHaarCrossedProduct B.alg.action ρ) isClosed_closure
    (reducedAlgebra.{u, v} ρ B) (reducedAlgebra_eq_subObject.{u, v} ρ B) p hp p hp HEq.rfl

theorem reducedIdemClass_objClass {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [SecondCountableTopology Γ] [LocallyCompactSpace Γ] [T2Space Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] (ρ : Measure Γ) [IsHaarMeasure ρ] [InnerRegular ρ]
    [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] (B : Obj.{u} ℂ Γ)
    (p : UniversalReducedHaarCrossedProduct B.alg.action ρ) (hp : p * p = p) :
    reducedIdemClass.{u, v} ρ B p hp = objClass (reducedAlgebra.{u, v} ρ B) p hp :=
  letI := subKGroup.{max u v} (UniversalReducedHaarCrossedProduct B.alg.action ρ) isClosed_closure
  (AddEquiv.symm_apply_eq (reducedSubEquiv.{u, v} ρ B)).mpr
    (reducedSubEquiv_objClass.{u, v} ρ B p hp).symm

end Proof

attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.Analytic.idealIdempotentKZero

theorem reducedIdemClass_eq {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [SecondCountableTopology Γ] [LocallyCompactSpace Γ] [T2Space Γ] [MeasurableSpace Γ]
    [BorelSpace Γ] (ρ : Measure Γ) [IsHaarMeasure ρ] [InnerRegular ρ] [BottData ℂ]
    [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] (B : Obj.{u} ℂ Γ)
    (p : UniversalReducedHaarCrossedProduct B.alg.action ρ) (hp : p * p = p) :
    reducedIdemClass.{u, v} ρ B p hp =
      (idealIdempotentKZero (𝕜 := ℂ) p hp : (reducedLift.{u, v} ρ 0).obj B) :=
  (reducedIdemClass_objClass.{u, v} ρ B p hp).trans rfl

end Bost.Criterion.Haar.Green
