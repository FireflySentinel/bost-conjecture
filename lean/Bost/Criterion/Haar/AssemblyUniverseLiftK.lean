module

public import Bost.Criterion.Haar.AssemblyUniverseLift

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.TopK.map Bost.Analytic.scalarQuotient
  Bost.Analytic.nonUnitalKComparisonMap Bost.TopK.K
set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.Analytic.RelativeK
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

theorem transportK_liftK {A B : Obj.{u} 𝕜 G} (x : A ⟶ B)
    (c : NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A.alg) 0) :
    universeTransportK μ ν e he B (liftK μ 0 x c) =
      liftK ν 0 ((groupPullback.{u} (𝕜 := 𝕜) e).map x)
        (universeTransportK μ ν e he A c) := by
  have h := NatTrans.naturality_apply (transportNat.{u,v} (𝕜 := 𝕜) μ ν e he) x (liftIn μ A c)
  have h' : transportValue μ ν e he B ((lift μ 0).map x (liftIn μ A c)) =
      (lift.{u,0} (𝕜 := 𝕜) ν 0).map ((groupPullback.{u} (𝕜 := 𝕜) e).map x)
        (transportValue μ ν e he A (liftIn μ A c)) := congrArg ULift.down h
  have e₁ : liftValue ν _ (transportValue μ ν e he B ((lift μ 0).map x (liftIn μ A c))) =
      universeTransportK μ ν e he B (liftK μ 0 x c) :=
    (liftValue_liftIn ν _ _).trans (congrArg (universeTransportK μ ν e he B)
      ((liftValue_map μ x _).trans (congrArg (liftK μ 0 x) (liftValue_liftIn μ A c))))
  have e₂ : liftValue ν _ ((lift.{u,0} (𝕜 := 𝕜) ν 0).map ((groupPullback.{u} (𝕜 := 𝕜) e).map x)
        (transportValue μ ν e he A (liftIn μ A c))) =
      liftK ν 0 ((groupPullback.{u} (𝕜 := 𝕜) e).map x) (universeTransportK μ ν e he A c) :=
    (liftValue_map ν _ _).trans (congrArg (liftK ν 0 ((groupPullback.{u} (𝕜 := 𝕜) e).map x))
      ((liftValue_liftIn ν _ _).trans
        (congrArg (universeTransportK μ ν e he A) (liftValue_liftIn μ A c))))
  exact e₁.symm.trans ((congrArg (liftValue ν _) h').trans e₂)

end Bost.Criterion.Haar
