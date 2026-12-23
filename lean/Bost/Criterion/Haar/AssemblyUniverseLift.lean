module

public import Bost.Criterion.Haar.AssemblyUniverseGroup

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.TopK.map Bost.Analytic.scalarQuotient
  Bost.Analytic.nonUnitalKComparisonMap Bost.TopK.K
open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct TopSide

universe u v

attribute [local instance] Top.group

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [IsHaarMeasure ν]
  (e : H ≃ₜ* G) (he : MeasurePreserving e ν μ)

def liftIn (A : Obj.{u} 𝕜 G) :
    NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A.alg) 0 →+ (lift.{u,v} (𝕜 := 𝕜) μ 0).obj A :=
  ((eqToHom (lift_obj_eq μ 0 A).symm).hom).comp
    (kIn.{max u v} (B := algebra μ A) (fromCrossed μ A.alg A.admissible)
      (continuous_fromCrossed μ A.alg A.admissible))

theorem liftValue_liftIn (A : Obj.{u} 𝕜 G)
    (c : NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A.alg) 0) :
    liftValue μ A (liftIn μ A c) = c :=
  (congrArg (kOut.{max u v} (C := algebra μ A) (toCrossed μ A.alg A.admissible)
      (continuous_toCrossed μ A.alg A.admissible))
    (hom_eqToHom_cancel (lift_obj_eq μ 0 A) _)).trans
  (kComparison_inverse 0 (fromCrossed μ A.alg A.admissible) (toCrossed μ A.alg A.admissible)
    (continuous_fromCrossed μ A.alg A.admissible) (continuous_toCrossed μ A.alg A.admissible)
    (fun _ => rfl) c)

theorem liftIn_liftValue (A : Obj.{u} 𝕜 G) (z : (lift.{u,v} (𝕜 := 𝕜) μ 0).obj A) :
    liftIn μ A (liftValue μ A z) = z :=
  (congrArg (eqToHom (lift_obj_eq μ 0 A).symm).hom
    (kComparison_inverse 0 (toCrossed μ A.alg A.admissible) (fromCrossed μ A.alg A.admissible)
      (continuous_toCrossed μ A.alg A.admissible) (continuous_fromCrossed μ A.alg A.admissible)
      (fun _ => rfl) ((eqToHom (lift_obj_eq μ 0 A)).hom z))).trans
  (hom_eqToHom_cancel (lift_obj_eq μ 0 A).symm z)

theorem liftValue_map {A B : Obj.{u} 𝕜 G} (x : A ⟶ B) (z : (lift.{u,v} (𝕜 := 𝕜) μ 0).obj A) :
    liftValue μ B ((lift μ 0).map x z) = liftK μ 0 x (liftValue μ A z) :=
  (congrArg (fun w => liftValue μ B ((lift μ 0).map x w)) (liftIn_liftValue μ A z).symm).trans
    (liftValue_map_liftPoint μ A.alg A.admissible B x (liftValue μ A z))

def transportValue (A : Obj.{u} 𝕜 G) :
    (lift.{u,v} (𝕜 := 𝕜) μ 0).obj A →+
      (lift.{u,0} (𝕜 := 𝕜) ν 0).obj ((groupPullback.{u} (𝕜 := 𝕜) e).obj A) :=
  (liftIn ν _).comp ((universeTransportK μ ν e he A).comp (liftValue μ A))

def transportMor (A : Obj.{u} 𝕜 G) :
    (lift.{u,v} (𝕜 := 𝕜) μ 0).obj A ⟶
      (groupPullback.{u} (𝕜 := 𝕜) e ⋙ lift.{u,0} (𝕜 := 𝕜) ν 0 ⋙ AddCommGrpCat.uliftFunctor.{v}).obj A :=
  AddCommGrpCat.ofHom (X := ↑((lift.{u,v} (𝕜 := 𝕜) μ 0).obj A))
    (Y := ULift.{v} ↑((lift.{u,0} (𝕜 := 𝕜) ν 0).obj ((groupPullback.{u} (𝕜 := 𝕜) e).obj A)))
    (AddEquiv.ulift.symm.toAddMonoidHom.comp (transportValue μ ν e he A))

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.Analytic.RelativeK

def transportNat :
    lift.{u,v} (𝕜 := 𝕜) μ 0 ⟶
      groupPullback.{u} (𝕜 := 𝕜) e ⋙ lift.{u,0} (𝕜 := 𝕜) ν 0 ⋙ AddCommGrpCat.uliftFunctor.{v} where
  app A := transportMor μ ν e he A
  naturality A B x := by
    refine Criterion.naturality (U := lift.{u,v} (𝕜 := 𝕜) μ 0)
      (V := groupPullback.{u} (𝕜 := 𝕜) e ⋙ lift.{u,0} (𝕜 := 𝕜) ν 0 ⋙ AddCommGrpCat.uliftFunctor.{v})
      (fun A => transportMor μ ν e he A) (fun {A B} f => ?_) x
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    apply ULift.ext
    change liftIn ν _ (universeTransportK μ ν e he B
        (liftValue μ B ((lift μ 0).map (ofHom f) z))) =
      (lift ν 0).map ((groupPullback e).map (ofHom f))
        (liftIn ν _ (universeTransportK μ ν e he A (liftValue μ A z)))
    have h₁ : liftValue μ B ((lift μ 0).map (ofHom f) z) =
        nonUnitalKComparisonMap (crossed μ f) (continuous_crossed μ f) 0 (liftValue μ A z) :=
      (liftValue_map μ (ofHom f) z).trans (DFunLike.congr_fun (liftK_ofHom μ 0 f) _)
    have h₂ : (groupPullback.{u} (𝕜 := 𝕜) e).map (ofHom f) =
        ofHom (f.pullback e.toMonoidHom e.continuous) :=
      pullback_map_ofHom _ _ f
    refine (congrArg (liftIn ν _) ((congrArg (universeTransportK μ ν e he B) h₁).trans
      (transportK_crossed μ ν e he f _))).trans ?_
    refine (congrArg (liftIn ν _) ?_).trans (liftIn_liftValue ν _ _)
    refine Eq.symm ((liftValue_map ν _ _).trans ?_)
    refine (congrArg₂ (fun m c => liftK ν 0 m c) h₂ (liftValue_liftIn ν _ _)).trans ?_
    exact DFunLike.congr_fun (liftK_ofHom ν 0 (f.pullback e.toMonoidHom e.continuous)) _

end Bost.Criterion.Haar
