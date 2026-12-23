module

public import Bost.Criterion.Gamma.DescentData
public import Bost.Criterion.Haar.ReducedLift
public import Bost.KK.ScalarIndex.Omega

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar

universe u v

attribute [local irreducible] HomotopyGroup.commGroup

def omegaEquivThrough {A : Type*} [AddZeroClass A]
    (X : KK.Obj.{u} ℂ ScalarIndex.singletonGroup)
    (c : A ≃+ NonUnitalK ℂ (I := X.alg.carrier) 0) (h : Function.Bijective (ScalarIndex.omega X)) :
    A ≃+ (ScalarIndex.scalarObj.{u,0} ℂ ScalarIndex.singletonGroup ⟶ X) :=
  c.trans (AddEquiv.ofBijective (ScalarIndex.omega X) h).symm

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (D : Obj.{u} ℂ G)

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
def reducedTrivialK : (reducedLift.{u,v} μ 0).obj D ≃+
    NonUnitalK ℂ (I := (reducedTrivialObj μ ScalarIndex.singletonGroup D).alg.carrier) 0 :=
  AddEquiv.refl _

attribute [local irreducible] reducedTrivialObj OAI.WeakPureInfiniteness.spatialAmbientCStar in
def reducedScalarEquiv
    (h : Function.Bijective (ScalarIndex.omega
      (reducedTrivialObj μ ScalarIndex.singletonGroup D))) :
    (reducedLift.{u,v} μ 0).obj D ≃+
      (ScalarIndex.scalarObj.{max u v,0} ℂ ScalarIndex.singletonGroup ⟶
        reducedTrivialObj μ ScalarIndex.singletonGroup D) :=
  omegaEquivThrough (reducedTrivialObj μ ScalarIndex.singletonGroup D) (reducedTrivialK μ D) h

end Bost.Criterion.Gamma
