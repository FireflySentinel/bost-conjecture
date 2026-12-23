module

public import Bost.Criterion.Haar.GreenLinking
public import Bost.Criterion.Haar.GreenEquivSubClassEq
public import Bost.Criterion.Gamma.InducedAssemblyRight

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure Set Topology Filter ContinuousLinearMap
  TopologicalSpace
open scoped Classical ZeroAtInfty BoundedContinuousFunction Pointwise CStarAlgebra

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact Lafforgue.Dirac MeyerNest TopSide Criterion.Haar
  Criterion.Haar.Green Criterion.Gamma

universe u v

set_option allowUnsafeReducibility true
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
  Bost.TopK.map Bost.Analytic.scalarQuotient Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)] [hc : CompactSpace H]

local instance inducedLeftLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedLeftSecondCountable : SecondCountableTopology H :=
  TopologicalSpace.Subtype.secondCountableTopology (H : Set G)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

def GreenIdem (B : Obj.{max u v} ℂ H)
    (e : (lift.{max u v, v} (𝕜 := ℂ) ν 0).obj B →
      (reducedLift.{max u v, v} μ 0).obj (B.ind.{u,v} H)) : Prop :=
  ∀ (x : (lift.{max u v, v} (𝕜 := ℂ) ν 0).obj B)
    (q : UniversalReducedHaarCrossedProduct B.alg.action ν) (hq : q * q = q)
    (_ : (reducedComparisonNat.{max u v, v} ν 0).app B x =
      Criterion.Haar.Green.reducedIdemClass.{max u v, v} ν B q hq)
    (g : HaarCrossedProduct (inducedAction H B.alg.action) μ) (_ : g * g = g)
    (hp : universalRegularHaarComparison (inducedAction H B.alg.action) μ g *
        universalRegularHaarComparison (inducedAction H B.alg.action) μ g =
      universalRegularHaarComparison (inducedAction H B.alg.action) μ g)
    (y : Lp (faithfulCoefficientHilbert B.alg.carrier).Carrier 2 ν →L[ℂ]
      Lp (faithfulCoefficientHilbert B.alg.carrier).Carrier 2 μ)
    (_ : y ∈ vectorSpace μ H ν B.alg.action (faithfulCoefficientRepresentation B.alg.carrier))
    (_ : (adjoint y).comp y = q.val)
    (_ : y.comp (adjoint y) =
      inducedIntegrated μ H B.alg.action (faithfulCoefficientRepresentation B.alg.carrier) g),
    e x = Criterion.Haar.Green.reducedIdemClass.{max u v, v} μ (B.ind.{u,v} H)
      (universalRegularHaarComparison (inducedAction H B.alg.action) μ g) hp

variable {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

omit [IsProbabilityMeasure ν] in
theorem inducedPoint_eq_of (Z : CocompactSubspace G S) (c : Cutoff μ Z)
    (B : Obj.{max u v} ℂ H) (f : EquivHom (spaceObj.{max u v, v} ℂ Z) (B.ind.{u,v} H))
    (e : (lift.{max u v, v} (𝕜 := ℂ) ν 0).obj B →
      (reducedLift.{max u v, v} μ 0).obj (B.ind.{u,v} H))
    (he : GreenIdem.{u,v} H μ ν B e) (x : (lift.{max u v, v} (𝕜 := ℂ) ν 0).obj B)
    (q : UniversalReducedHaarCrossedProduct B.alg.action ν) (hq : q * q = q)
    (hx : (reducedComparisonNat.{max u v, v} ν 0).app B x =
      Criterion.Haar.Green.reducedIdemClass.{max u v, v} ν B q hq)
    (y : Lp (faithfulCoefficientHilbert B.alg.carrier).Carrier 2 ν →L[ℂ]
      Lp (faithfulCoefficientHilbert B.alg.carrier).Carrier 2 μ)
    (hy : y ∈ vectorSpace μ H ν B.alg.action (faithfulCoefficientRepresentation B.alg.carrier))
    (hsource : (adjoint y).comp y = q.val)
    (hrange : y.comp (adjoint y) =
      inducedIntegrated μ H B.alg.action (faithfulCoefficientRepresentation B.alg.carrier)
        (crossed μ f (c.projection ℂ (-1/2)))) :
    e x = (reducedLift.{max u v, v} μ 0).map (ofHom f)
      ((reducedComparisonNat.{max u v, v} μ 0).app (spaceObj.{max u v, v} ℂ Z)
        (point.{max u v, v} μ ℂ Z)) := by
  have hg : crossed μ f (c.projection ℂ (-1/2)) * crossed μ f (c.projection ℂ (-1/2)) =
      crossed μ f (c.projection ℂ (-1/2)) :=
    (map_mul (crossed μ f) _ _).symm.trans
      (congrArg (crossed μ f) (c.projection_idempotent ℂ (-1/2)))
  have : (B.ind.{u,v} H).alg.action.StronglyContinuous := (B.ind.{u,v} H).continuous
  have : (B.ind.{u,v} H).alg.action.PreservesStar := (B.ind.{u,v} H).admissible.1
  have hgu : universalRegularHaarComparison (B.ind.{u,v} H).alg.action μ
          (crossed μ f (c.projection ℂ (-1/2))) *
        universalRegularHaarComparison (B.ind.{u,v} H).alg.action μ
          (crossed μ f (c.projection ℂ (-1/2))) =
      universalRegularHaarComparison (B.ind.{u,v} H).alg.action μ
        (crossed μ f (c.projection ℂ (-1/2))) :=
    ((universalRegularHaarComparison (B.ind.{u,v} H).alg.action μ).map_mul' _ _).symm.trans
      (congrArg (universalRegularHaarComparison (B.ind.{u,v} H).alg.action μ) hg)
  exact (he x q hq hx (crossed μ f (c.projection ℂ (-1/2))) hg hgu y hy hsource hrange).trans
    ((reducedIdemClass_eq.{max u v, v} μ (B.ind.{u,v} H) _ hgu).trans
      (comparison_point_map.{u,v} μ Z c (B.ind.{u,v} H) f hgu).symm)

end Bost.Simplicial
