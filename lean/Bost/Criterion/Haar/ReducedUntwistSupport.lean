module

public import Bost.Criterion.Haar.ReducedUntwistSupportRep
public import Bost.Criterion.Haar.ReducedUntwistCLM
public import Bost.Criterion.Haar.ReducedUntwistGroup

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
local notation "P" => actionCLM (trivialV V) X
local notation "S" => actionCLM V X
local notation "R" => unitaryCLM V X

local notation "i" => reducedCompactIncl V X
local notation "ρD" => faithfulCoefficientRepresentation D
local notation "hL" => reducedCompactLeftIdeal V X

variable [IsTopologicalGroup G]

theorem reducedUntwist_coefficient (g t : G) (a : K) :
    reducedSupportedUnitary V X t * reducedSupportedRep V X (compactAction E t⁻¹ a) =
      reducedSupportedRep V X (plainAction V X t⁻¹ ((innerUntwisting V X).transform g a)) *
        reducedSupportedUnitary V X (g⁻¹*t) := by
  apply supportedGroup_mul_eq (i) (ρD) (hL) (reducedUnitaryMonoid V X)
  apply Subtype.ext
  change (R) t * ((S) t⁻¹ * a.val.val * (S) (t⁻¹)⁻¹) =
    ((P) t⁻¹ * (a.val.val * (R) g) * (P) (t⁻¹)⁻¹) * (R) (g⁻¹*t)
  rw [inv_inv]
  exact reducedUntwist_CLM V X g t a

end Bost.Criterion.Haar
