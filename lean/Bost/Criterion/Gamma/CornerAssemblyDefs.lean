module

public import Bost.Criterion.Gamma.CornerAssemblyRange
public import Bost.Criterion.Gamma.CornerSourceMap
public import Bost.Criterion.Gamma.CornerInjective

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set ContinuousLinearMap
open scoped ENNReal ZeroAtInfty InnerProductSpace Pointwise CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.TopSide

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder

attribute [local instance] Bost.Criterion.Haar.reducedCarrierCStar Bost.Criterion.Haar.reducedCarrierRing
  Bost.Criterion.Haar.reducedCarrierModule Bost.Criterion.Haar.reducedCarrierAdd

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation Bost.Criterion.Gamma.cornerHilbert

def cornerRepresentation (K : Obj.{max u v} ℂ G)
    (σ' : K.alg.carrier →⋆ₙₐ[ℂ] (cornerHilbert.{max u v,v} μ D →L[ℂ] cornerHilbert.{max u v,v} μ D)) :=
  (NonUnitalStarSubalgebraClass.subtype _).comp
    (haarReducedRegularComparison K.alg.action μ (faithfulCoefficientRepresentation K.alg.carrier) σ'
      (faithfulCoefficientRepresentation_injective K.alg.carrier))

theorem cornerRepresentation_injective (K : Obj.{max u v} ℂ G)
    (σ' : K.alg.carrier →⋆ₙₐ[ℂ] (cornerHilbert.{max u v,v} μ D →L[ℂ] cornerHilbert.{max u v,v} μ D))
    (hσ : Function.Injective σ') : Function.Injective (cornerRepresentation.{u,v} μ D K σ') :=
  fun _ _ h => haarReducedRegularComparison_injective K.alg.action μ
    (faithfulCoefficientRepresentation K.alg.carrier) σ'
    (faithfulCoefficientRepresentation_injective K.alg.carrier) hσ (Subtype.ext h)

def cornerLambda :=
  (NonUnitalStarSubalgebraClass.subtype _).comp
    (haarReducedRegularComparison D.alg.action μ (faithfulCoefficientRepresentation D.alg.carrier)
      (essentialCoefficient D) (faithfulCoefficientRepresentation_injective D.alg.carrier))

theorem cornerLambda_apply (r : reducedCarrier μ D) :
    cornerLambda.{u,v} μ D r = cornerRegular.{max u v,v} μ D r := rfl

def cornerTargetIsometry {S : Type (max u v)} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    [ProperSMul G S] (Y : CocompactSubspace G S) (θ : CentralAction D Y) (c : Cutoff μ Y) :=
  (cutoffIsometry c (cornerCentral.{max u v,v} μ D θ)).comp (cornerFirst.{max u v,v} μ D)

theorem adjoint_cornerTargetIsometry {S : Type (max u v)} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    [ProperSMul G S] (Y : CocompactSubspace G S) (θ : CentralAction D Y) (c : Cutoff μ Y) :
    adjoint (cornerTargetIsometry.{u,v} μ D Y θ c) =
      (adjoint (cornerFirst.{max u v,v} μ D)).comp
        (adjoint (cutoffIsometry c (cornerCentral.{max u v,v} μ D θ))) :=
  adjoint_comp _ _

end Bost.Criterion.Gamma
