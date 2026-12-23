module

public import Bost.Criterion.Gamma.DescentNaturalOmega

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Criterion.Haar

universe u v

attribute [local irreducible] HomotopyGroup.commGroup OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  {D D' : Obj.{u} ℂ G} (f : EquivHom D D')

local instance descentNaturalPushSourceOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance descentNaturalPushSourceStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance descentNaturalPushTargetOrder : PartialOrder D'.alg.carrier := CStarAlgebra.spectralOrder _
local instance descentNaturalPushTargetStarOrder : StarOrderedRing D'.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

theorem reducedScalarEquiv_push
    (h : Function.Bijective (ScalarIndex.omega
      (reducedTrivialObj μ ScalarIndex.singletonGroup D)))
    (h' : Function.Bijective (ScalarIndex.omega
      (reducedTrivialObj μ ScalarIndex.singletonGroup D')))
    (z : (reducedLift.{u,v} μ 0).obj D) :
    reducedScalarEquiv μ D' h' ((reducedLift.{u,v} μ 0).map (ofHom f) z) =
      reducedScalarEquiv μ D h z ≫ ofHom (reducedPushSingleton μ f) := by
  refine h'.injective ?_
  refine (omega_reducedScalarEquiv μ h' _).trans ?_
  refine Eq.symm ((omega_push (reducedPushSingleton μ f) (reducedScalarEquiv μ D h z)).trans ?_)
  refine (congrArg (nonUnitalKComparisonMap (reducedPushSingleton μ f).toHom.toNonUnitalAlgHom
    (Criterion.Haar.continuous (reducedPushSingleton μ f)) 0)
    (omega_reducedScalarEquiv μ h z)).trans ?_
  exact reducedTrivialK_map μ f z

end Bost.Criterion.Gamma
