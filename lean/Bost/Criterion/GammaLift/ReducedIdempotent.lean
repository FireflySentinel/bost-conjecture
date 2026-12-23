module

public import Bost.Criterion.Gamma.ReducedCast
public import Bost.Criterion.Gamma.Descent

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure CategoryTheory

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Haar Criterion.Haar Criterion.Gamma

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar
  HomotopyGroup.commGroup

theorem omegaEquivThrough_projection {A : Type*} [AddZeroClass A]
    (X : KK.Obj.{u} ℂ ScalarIndex.singletonGroup)
    (e : A ≃+ NonUnitalK ℂ (I := X.alg.carrier) 0)
    (hb : Function.Bijective (ScalarIndex.omega X)) (z : A) (p : X.alg.carrier)
    (hp : p * p = p) (hps : star p = p) (hz : e z = idealIdempotentKZero (𝕜 := ℂ) p hp) :
    omegaEquivThrough X e hb z = ofHom (ScalarIndex.scalarProjectionHom X p hp hps) :=
  (AddEquiv.ofBijective (ScalarIndex.omega X) hb).symm_apply_eq.mpr
    (hz.trans (ScalarIndex.omega_projection X p hp hps).symm)

theorem reducedClass_of_idempotent (D : Obj.{max u v} ℂ G)
    (z : (reducedLift.{max u v,v} μ 0).obj D)
    (p : (reducedTrivialObj.{max u v,v,0} μ ScalarIndex.singletonGroup D).alg.carrier)
    (hp : p * p = p) (hps : star p = p)
    (hz : reducedTrivialK.{max u v,v} μ D z = idealIdempotentKZero (𝕜 := ℂ) p hp) :
    reducedClass.{u,v} μ D z =
      ofHom trivialUnit ≫ ofHom ((ScalarIndex.scalarProjectionHom
        (reducedTrivialObj.{max u v,v,0} μ ScalarIndex.singletonGroup D) p hp hps).pullback
        (1 : G →* ScalarIndex.singletonGroup) continuous_const) := by
  have h : reducedScalarEquiv.{max u v,v} μ D (ScalarIndex.omega_bijective _) z =
      ofHom (ScalarIndex.scalarProjectionHom
        (reducedTrivialObj.{max u v,v,0} μ ScalarIndex.singletonGroup D) p hp hps) :=
    omegaEquivThrough_projection _ (reducedTrivialK.{max u v,v} μ D) _ z p hp hps hz
  unfold reducedClass
  rw [h, KK.pullback_map_ofHom]
  rfl

end Bost.Criterion.GammaLift
