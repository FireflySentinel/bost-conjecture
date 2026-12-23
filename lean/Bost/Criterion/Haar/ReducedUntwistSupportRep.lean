module

public import Bost.Criterion.Haar.ReducedUntwistSupportCore

@[expose] public noncomputable section

open ContinuousLinearMap MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact Universal

universe u v
variable {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace ℂ G) (X : Obj.{u} ℂ G)

set_option backward.isDefEq.respectTransparency false

local notation "B" => X.alg.carrier
local notation "M" => hilb (𝕜 := ℂ) B V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact E
local notation "D" => HilbertModule.adjointable M

local notation "i" => reducedCompactIncl V X
local notation "ρD" => faithfulCoefficientRepresentation D
local notation "hL" => reducedCompactLeftIdeal V X
local notation "σ" => supportedRepresentation (i) (ρD) (hL)

def reducedSupportedRep : ↥K →⋆ₙₐ[ℂ] ((reducedSupport V X) →L[ℂ] (reducedSupport V X)) :=
  (σ).comp (i)

def reducedSupportedUnitary : G →* ((reducedSupport V X) →L[ℂ] (reducedSupport V X)) :=
  supportedGroup (i) (ρD) (hL) (reducedUnitaryMonoid V X)

theorem reducedSupportedRep_injective : Function.Injective (reducedSupportedRep V X) :=
  supportedRepresentation_injective_on (i) (ρD) (hL) (reducedCompactIncl_injective V X)
    (faithfulCoefficientRepresentation_injective ↥D)

theorem reducedSupportedUnitary_norm (g : G) (x : reducedSupport V X) :
    ‖reducedSupportedUnitary V X g x‖ = ‖x‖ :=
  supportedGroup_norm (i) (ρD) (hL) (reducedUnitaryMonoid V X) (unitaryAdj_le V X) g x

theorem reducedSupportedUnitary_continuous (x : reducedSupport V X) :
    Continuous fun g => reducedSupportedUnitary V X g x := by
  apply supportedGroup_continuous (i) (ρD) (hL) (reducedUnitaryMonoid V X) (unitaryAdj_le V X) _ x
  intro a
  have h := (M).continuous_compact_mul_left (unitaryAdj V X) zero_le_one
    (unitaryAdj_le V X) (unitary_continuous V X) a.property
  exact h.subtype_mk _

end Bost.Criterion.Haar
