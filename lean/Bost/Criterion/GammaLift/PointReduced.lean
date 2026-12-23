module

public import Bost.Criterion.GammaLift.PointCycle
public import Bost.Criterion.GammaLift.ReducedIdempotent
public import Bost.Criterion.Gamma.Descent
public import Bost.Criterion.Gamma.PointClass

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap CategoryTheory
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement LocallyCompact Haar TopSide Criterion.Haar
  Criterion.Haar.Top Criterion.Gamma Criterion.Gamma.Regular

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {L : CocompactSubspace G S} (c : Cutoff μ L)

attribute [-instance] Complex.instNormedField Complex.instDenselyNormedField

attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

local notation "D" => spaceObj (G := G) ℂ L

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

def pointK : (reducedLift.{max u v,v} μ 0).obj (spaceObj (G := G) ℂ L) :=
  (reducedComparisonNat.{max u v,v} μ 0).app D (point.{max u v,v} μ ℂ L)

theorem reducedClass_pointK :
    reducedClass.{u,v} μ D (pointK.{u,v} μ (L := L)) = ofHom (pointUnit.{u,v} μ c) := by
  refine (reducedClass_of_idempotent.{u,v} μ D (pointK.{u,v} μ (L := L)) (pointElement.{u,v} μ c)
    (pointElement_mul.{u,v} μ c) (pointElement_star.{u,v} μ c) ?_).trans ?_
  · exact reducedComparison_point.{max u v,v} μ L c (pointProjection.{u,v} μ c)
      (pointProjection_idempotent.{u,v} μ c) rfl
  · exact (ofHom_comp _ _).symm.trans (congrArg ofHom (EquivHom.ext fun _ => rfl))

end Bost.Criterion.GammaLift
