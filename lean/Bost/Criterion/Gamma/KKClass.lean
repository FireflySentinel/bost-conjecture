module

public import Bost.Criterion.Gamma.Cycle
public import Bost.Criterion.Gamma.GenericCycle

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v

attribute [local irreducible] reducedTrivialObj

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y)

def descentKKClass :=
  genericClass Y (reducedTrivialObj μ G D) D (coeffModule μ D) (act μ D)
    (actCLM_one μ D) (actCLM_mul μ D) (equivariant μ D).act_right (equivariant μ D).act_inner
    (continuous_act μ D) (countablyGenerated_coeffModule μ D)
    (centralRepresentation μ D θ) (objRepresentation μ D) (objRepresentation_commute μ D θ)
    (reducedTrivialObj_action μ D) (act_central_mul μ D Y θ) (compact_central_mul μ D Y θ)

end Bost.Criterion.Gamma.Regular
