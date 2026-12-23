module

public import Bost.Criterion.Gamma.DescentNaturalUnit
public import Bost.Criterion.Gamma.ReducedCast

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

local instance descentOmegaSourceOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance descentOmegaSourceStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance descentOmegaTargetOrder : PartialOrder D'.alg.carrier := CStarAlgebra.spectralOrder _
local instance descentOmegaTargetStarOrder : StarOrderedRing D'.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def reducedPushSingleton : EquivHom (reducedTrivialObj μ ScalarIndex.singletonGroup D)
    (reducedTrivialObj μ ScalarIndex.singletonGroup D') where
  toHom := universalReducedHaarMap μ f.toHom f.equivariant
  equivariant _ _ := rfl

theorem reducedLift_map_apply (z : (reducedLift.{u,v} μ 0).obj D) :
    (reducedLift.{u,v} μ 0).map (ofHom f) z = (image (reducedFunctor μ 0) f) z :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (reducedLift_hom μ 0 f)) z

attribute [local irreducible] reducedLift in
theorem reducedTrivialK_map (z : (reducedLift.{u,v} μ 0).obj D) :
    nonUnitalKComparisonMap (reducedPushSingleton μ f).toHom.toNonUnitalAlgHom
        (Criterion.Haar.continuous (reducedPushSingleton μ f)) 0 (reducedTrivialK μ D z) =
      reducedTrivialK μ D' ((reducedLift.{u,v} μ 0).map (ofHom f) z) := by
  rw [reducedLift_map_apply]
  rfl

theorem omega_reducedScalarEquiv
    (h : Function.Bijective (ScalarIndex.omega
      (reducedTrivialObj μ ScalarIndex.singletonGroup D)))
    (z : (reducedLift.{u,v} μ 0).obj D) :
    ScalarIndex.omega (reducedTrivialObj μ ScalarIndex.singletonGroup D)
        (reducedScalarEquiv μ D h z) = reducedTrivialK μ D z :=
  (AddEquiv.ofBijective _ h).apply_symm_apply (reducedTrivialK μ D z)

end Bost.Criterion.Gamma
