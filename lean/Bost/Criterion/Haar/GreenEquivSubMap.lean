module

public import Bost.Criterion.Haar.GreenEquivSub
public import Bost.Criterion.Haar.GreenCornerSubLaws

@[expose] public noncomputable section

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.Analytic.nonUnitalKComparisonMap

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar.Green

open Analytic LocallyCompact KK Statement

universe u v w

local instance greenSubMapOrder {Γ : Type*} [Group Γ] [TopologicalSpace Γ] (X : Obj.{u} ℂ Γ) :
    PartialOrder X.alg.carrier :=
  CStarAlgebra.spectralOrder _

local instance greenSubMapStarOrder {Γ : Type*} [Group Γ] [TopologicalSpace Γ] (X : Obj.{u} ℂ Γ) :
    StarOrderedRing X.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def subObjectHom {E E' : Type w} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra E']
    (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E))
    (S' : NonUnitalStarSubalgebra ℂ E') (hS' : IsClosed (S' : Set E')) (q : ↥S →⋆ₙₐ[ℂ] ↥S') :
    subObject S hS ⟶ subObject S' hS' :=
  letI := closedSubalgebraCStar S hS
  ⟨(closedSubTarget S' hS' q).toNonUnitalAlgHom,
    continuous_nonUnitalCStarHom (closedSubTarget S' hS' q)⟩

theorem subObjectHom_map [BottData ℂ] [NeZero (BottData.d ℂ)] {E E' : Type w} [NonUnitalCStarAlgebra E]
    [NonUnitalCStarAlgebra E'] (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E))
    (S' : NonUnitalStarSubalgebra ℂ E') (hS' : IsClosed (S' : Set E')) (q : ↥S →⋆ₙₐ[ℂ] ↥S')
    (y : (BanachAlgebraObject.kFunctor.{w} 0).obj (subObject S hS)) :
    subObjectEquiv S' hS' ((BanachAlgebraObject.kFunctor.{w} 0).map (subObjectHom S hS S' hS' q) y) =
      subKPush S hS S' hS' q (subObjectEquiv S hS y) := by
  unfold BanachAlgebraObject.kFunctor
  rfl

theorem reducedAlgebraMap_eq_subObjectHom
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ]
    [LocallyCompactSpace Γ] [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ρ : Measure Γ)
    [IsHaarMeasure ρ] [InnerRegular ρ] [SFinite ρ] {X Y : Obj.{u} ℂ Γ} (f : EquivHom X Y) :
    reducedAlgebraMap.{u, v} ρ f =
      subObjectHom.{max u v} (UniversalReducedHaarCrossedProduct X.alg.action ρ) isClosed_closure
        (UniversalReducedHaarCrossedProduct Y.alg.action ρ) isClosed_closure
        (universalReducedHaarMap ρ f.toHom f.equivariant) :=
  BanachAlgebraObject.Hom.ext (NonUnitalAlgHom.ext fun _ => rfl)

theorem subObject_square [BottData ℂ] [NeZero (BottData.d ℂ)] {E E' : Type w} [NonUnitalCStarAlgebra E]
    [NonUnitalCStarAlgebra E'] (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E))
    (S' : NonUnitalStarSubalgebra ℂ E') (hS' : IsClosed (S' : Set E'))
    (C C' : BanachAlgebraObject.{w} ℂ) (h : C = subObject S hS) (h' : C' = subObject S' hS')
    (g : C ⟶ C') (q : ↥S →⋆ₙₐ[ℂ] ↥S') (hg : HEq g (subObjectHom S hS S' hS' q))
    (y : (BanachAlgebraObject.kFunctor.{w} 0).obj C) :
    subObjectEquiv S' hS' (kFunctorCongr h' ((BanachAlgebraObject.kFunctor.{w} 0).map g y)) =
      subKPush S hS S' hS' q (subObjectEquiv S hS (kFunctorCongr h y)) := by
  subst h
  subst h'
  obtain rfl := eq_of_heq hg
  exact subObjectHom_map S hS S' hS' q y

theorem reducedLift_map_kFunctor
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ]
    [LocallyCompactSpace Γ] [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ρ : Measure Γ)
    [IsHaarMeasure ρ] [InnerRegular ρ] [SFinite ρ] [BottData ℂ] [NeZero (BottData.d ℂ)]
    [NeZero (BottData.c ℂ)] {X Y : Obj.{u} ℂ Γ} (f : EquivHom X Y) :
    (reducedLift.{u, v} ρ 0).map (ofHom f) =
      (BanachAlgebraObject.kFunctor.{max u v} 0).map (reducedAlgebraMap.{u, v} ρ f) :=
  (reducedLift_hom.{u, v} ρ 0 f).trans rfl

theorem reducedSubEquiv_map
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ]
    [LocallyCompactSpace Γ] [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ρ : Measure Γ)
    [IsHaarMeasure ρ] [InnerRegular ρ] [SFinite ρ] [BottData ℂ] [NeZero (BottData.d ℂ)]
    [NeZero (BottData.c ℂ)] {X Y : Obj.{u} ℂ Γ} (f : EquivHom X Y)
    (x : (reducedLift.{u, v} ρ 0).obj X) :
    reducedSubEquiv.{u, v} ρ Y ((reducedLift.{u, v} ρ 0).map (ofHom f) x) =
      subKPush.{max u v} (UniversalReducedHaarCrossedProduct X.alg.action ρ) isClosed_closure
        (UniversalReducedHaarCrossedProduct Y.alg.action ρ) isClosed_closure
        (universalReducedHaarMap ρ f.toHom f.equivariant) (reducedSubEquiv.{u, v} ρ X x) :=
  (congrArg (fun m => reducedSubEquiv.{u, v} ρ Y (m x)) (reducedLift_map_kFunctor.{u, v} ρ f)).trans
    (subObject_square.{max u v} (UniversalReducedHaarCrossedProduct X.alg.action ρ) isClosed_closure
      (UniversalReducedHaarCrossedProduct Y.alg.action ρ) isClosed_closure
      (reducedAlgebra.{u, v} ρ X) (reducedAlgebra.{u, v} ρ Y)
      (reducedAlgebra_eq_subObject.{u, v} ρ X) (reducedAlgebra_eq_subObject.{u, v} ρ Y)
      (reducedAlgebraMap.{u, v} ρ f) (universalReducedHaarMap ρ f.toHom f.equivariant)
      (heq_of_eq (reducedAlgebraMap_eq_subObjectHom.{u, v} ρ f)) x)

end Bost.Criterion.Haar.Green
