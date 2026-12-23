module

public import Bost.Criterion.Gamma.CornerAssembly
public import Bost.Criterion.Gamma.CornerLinkVectorEquivariant
public import Bost.Criterion.Gamma.CornerLinkVectorPush
public import Bost.Criterion.Gamma.CornerLinkVectorRep
public import Bost.Criterion.Gamma.CornerPointBase
public import Bost.Criterion.Gamma.ReducedCast
public import Bost.Criterion.Gamma.DescentSectionGeneric

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap
open scoped ENNReal ZeroAtInfty InnerProductSpace CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External KK.ScalarIndex Haar Criterion.Haar TopSide

universe u v

attribute [local instance] Bost.Criterion.Haar.reducedCarrierCStar
  Bost.Criterion.Haar.reducedCarrierRing Bost.Criterion.Haar.reducedCarrierModule
  Bost.Criterion.Haar.reducedCarrierAdd

set_option allowUnsafeReducibility true

attribute [local irreducible] HomotopyGroup.commGroup OAI.WeakPureInfiniteness.spatialAmbientCStar
  Bost.Analytic.NonUnitalK Bost.Analytic.nonUnitalKComparisonMap
  Bost.LocallyCompact.faithfulCoefficientHilbert Bost.LocallyCompact.faithfulCoefficientRepresentation

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y)

theorem map_linkPush_pointK (c : Cutoff μ Y) (z : (reducedLift.{max u v,v} μ 0).obj D) :
    (reducedLift.{max u v,v} μ 0).map (ofHom (linkPush.{u,v} μ D Y θ))
        (pointK.{max u v,v} μ (spaceObj ℂ Y) (c.projection ℂ (-1/2))
          (c.projection_idempotent ℂ _) (c.projection_selfAdjoint ℂ)
          (reducedTrivialObj μ ScalarIndex.singletonGroup D) (reducedTrivialK μ D z)) =
      (reducedLift.{max u v,v} μ 0).map (ofHom (linkInclusion.{u,v} μ D Y θ)) z := by
  refine Exists.elim (exists_descent_cornerIsometry.{u,v} μ D Y θ c (linkObj.{u,v} μ D Y θ)
    (linkRep.{u,v} μ D Y θ) (linkRep_injective μ D Y θ) (linkInclusion.{u,v} μ D Y θ)
    (linkPush.{u,v} μ D Y θ) (linkVector.{u,v} μ D Y θ) (linkRep_linkVector μ D Y θ)
    (linkVector_equivariant μ D Y θ) (linkRep_second μ D Y θ) (linkRep_first μ D Y θ)
    (linkRep_linkPush μ D Y θ)) fun w hw => ?_
  have h := kComparison_comp_of_cornerIsometry
    (iS := Bost.Criterion.Haar.reducedCarrierCStar μ
      ((spaceObj ℂ Y).tensor (reducedTrivialObj μ G D))) hw 0 (reducedTrivialK μ D z)
  exact (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (reducedLift_hom.{max u v,v} μ 0 (linkPush.{u,v} μ D Y θ))) _).trans
    (h.trans (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (reducedLift_hom.{max u v,v} μ 0 (linkInclusion.{u,v} μ D Y θ))) z).symm)

end Bost.Criterion.Gamma
