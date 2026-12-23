module

public import Bost.Criterion.Gamma.CentralCommute
public import Bost.Criterion.Gamma.ModuleLift

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G Y]
  (θ : CentralAction D Y)

def objRepresentation : (reducedTrivialObj μ G D).alg.carrier →⋆ₙₐ[ℂ] (coeffModule μ D).adjointable := representation μ D

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [ContinuousSMul G Y]
    [ProperSMul G Y] in
theorem objRepresentation_commute (f : C₀(Y,ℂ)) (x : (reducedTrivialObj μ G D).alg.carrier) :
    centralRepresentation μ D θ f * objRepresentation μ D x =
      objRepresentation μ D x * centralRepresentation μ D θ f :=
  centralRepresentation_commute μ D θ f x

def cycleRepresentation :=
  moduleLift (coeffModule μ D) (centralRepresentation μ D θ) (objRepresentation μ D)
    (objRepresentation_commute μ D θ)

end Bost.Criterion.Gamma.Regular
