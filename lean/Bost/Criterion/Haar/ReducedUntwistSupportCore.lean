module

public import Bost.Criterion.Haar.ReducedMultiplierSupport
public import Bost.Criterion.Haar.ReducedMatrixTypes
public import Bost.Criterion.Haar.Inner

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

def reducedCompactIncl : ↥K →⋆ₙₐ[ℂ] ↥D := NonUnitalStarSubalgebraClass.subtype K

theorem reducedCompactIncl_injective : Function.Injective (reducedCompactIncl V X) := Subtype.coe_injective

def reducedUnitaryMonoid : G →* ↥D where
  toFun := unitaryAdj V X
  map_one' := Subtype.ext (unitary_one V X)
  map_mul' g h := Subtype.ext (unitary_mul V X g h)

theorem reducedCompactLeftIdeal (d : D) (a : K) :
    ∃ b : K, reducedCompactIncl V X b = d * reducedCompactIncl V X a :=
  ⟨⟨d * a.val,(M).adjointable_mul_mem_compact d a.property⟩,rfl⟩

local notation "i" => reducedCompactIncl V X
local notation "ρD" => faithfulCoefficientRepresentation D

abbrev reducedSupport := multiplierSupport (i) (ρD)

instance reducedSupportComplete : CompleteSpace ↥(reducedSupport V X) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

end Bost.Criterion.Haar
