module

public import Bost.Criterion.Haar.ReducedUntwistStabilizationTypes
public import Bost.Criterion.Haar.ReducedUntwistResult

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact Universal

universe u v
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (V : GHilbertSpace ℂ G) (X : Obj.{u} ℂ G) (μ : Measure G)
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

set_option Elab.async false
set_option backward.isDefEq.respectTransparency true

local notation "K" => compact (stabilizationModule V X)
local notation "TwistAct" => compactAction (stabilizationModule V X)
local notation "PlainAct" => plainAction V X
local notation "U" => innerUntwisting V X
local instance reducedUntwistResultOrder : PartialOrder ↥K := CStarAlgebra.spectralOrder _
local instance reducedUntwistResultStarOrder : StarOrderedRing ↥K := CStarAlgebra.spectralOrderedRing _

def reducedUntwistResult : ReducedUntwistingResult μ (U) := by
  have result := universalReducedUntwistingResult (B := ↥K) (H := ↥(reducedSupport V X))
    (α := TwistAct) (β := PlainAct) μ (U) (reducedSupportedRep V X) (reducedSupportedUnitary V X)
    (reducedSupportedUnitary_norm V X) (reducedSupportedUnitary_continuous V X)
    (reducedUntwist_coefficient V X) (reducedSupportedRep_injective V X)
  exact result

end Bost.Criterion.Haar
