module

public import Bost.Criterion.Gamma.Descent
public import Bost.Criterion.Gamma.DescentNaturalClass
public import Bost.Criterion.Gamma.DescentNaturalPush

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External Haar Criterion.Haar Regular

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (D D' : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S)

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

theorem reducedClass_push (f : EquivHom D D') (z : (reducedLift.{max u v,v} μ 0).obj D) :
    reducedClass.{u,v} μ D' ((reducedLift.{max u v,v} μ 0).map (ofHom f) z) =
      reducedClass.{u,v} μ D z ≫ ofHom (reducedPush.{u,v} μ f) := by
  have h := reducedScalarEquiv_push μ f (ScalarIndex.omega_bijective _)
    (ScalarIndex.omega_bijective _) z
  unfold reducedClass
  refine (congrArg (fun y => ofHom trivialUnit ≫ (KK.pullback.{max u v} (𝕜 := ℂ)
    (1 : G →* ScalarIndex.singletonGroup) continuous_const).map y) h).trans ?_
  refine (congrArg (ofHom trivialUnit ≫ ·) (Functor.map_comp _ _ _)).trans ?_
  exact (congrArg (fun x => ofHom trivialUnit ≫ (KK.pullback.{max u v} (𝕜 := ℂ)
      (1 : G →* ScalarIndex.singletonGroup) continuous_const).map
      (reducedScalarEquiv μ D (ScalarIndex.omega_bijective _) z) ≫ x)
    (KK.pullback_map_ofHom.{max u v} (𝕜 := ℂ) (1 : G →* ScalarIndex.singletonGroup)
      continuous_const (reducedPushSingleton μ f))).trans (Category.assoc _ _ _).symm

attribute [local irreducible] reducedTrivialObj reducedClass reducedLift

theorem descentNatural : DescentNatural.{u,v} μ D D' Y := fun θ θ' f hθ z =>
  descentOf_push (reducedClass.{u,v} μ D z) (reducedClass.{u,v} μ D' _) (reducedPush.{u,v} μ f)
    (reducedClass_push μ D D' f z) (descentKKClass.{u,v} μ D Y θ)
    (descentKKClass.{u,v} μ D' Y θ') (ofHom f) (descentKKClass_push.{u,v} μ f Y θ θ' hθ)

end Bost.Criterion.Gamma
