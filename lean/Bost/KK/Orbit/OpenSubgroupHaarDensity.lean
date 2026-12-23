module

public import Bost.KK.Orbit.OpenSubgroupHaarSpan

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty ENNReal symmDiff
open CategoryTheory MeasureTheory MeasureTheory.Measure Set Filter Topology

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] Obj.res Obj.pullback StarObj

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [SigmaFinite μ] [μ.InnerRegular]
  (U : OpenSubgroup G) (X : Obj.{u} 𝕜 U)

local notation "A" => X.alg.carrier
local notation "D" => GAlgebra.carrier (Obj.alg (indObj U X))
local notation "ν" => openSubgroupMeasure μ U
local notation "BA" => indAction U X
local notation "L" => HaarCrossedProduct X.alg.action ν
local notation "HR" => HaarCrossedProduct BA μ
local notation "o" => origin U
local notation "MF" => haarMatrixFamily μ U X

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem atCorner_baseHaar : ((MF).atCorner o) = baseHaar μ U X := by
  apply NonUnitalAlgHom.ext
  intro a
  change changeFrame BA μ (representatives U o) (representatives U o) (baseHaar μ U X a) = _
  rw [representatives_origin,changeFrame_one]

def baseHaarK (j : ℤ) :=
  nonUnitalKComparisonMap ((MF).atCorner o) ((MF).continuous_atCorner o) j

theorem baseHaarK_eq (j : ℤ) : type_of% (nonUnitalKComparisonMap_congr j (atCorner_baseHaar μ U X)
    ((MF).continuous_atCorner o)
    ((openSubgroupEmbedding_isometry U BA).continuous.comp (Criterion.Haar.continuous_crossed ν (baseInclude U X)))) :=
  nonUnitalKComparisonMap_congr j (atCorner_baseHaar μ U X) ((MF).continuous_atCorner o)
    ((openSubgroupEmbedding_isometry U BA).continuous.comp (Criterion.Haar.continuous_crossed ν (baseInclude U X)))

theorem baseHaar_bijective (j : ℤ) : type_of% ((MF).atCorner_bijective o (haarMatrixFamily_spans μ U X) j) :=
  (MF).atCorner_bijective o (haarMatrixFamily_spans μ U X) j

end Bost.KK.Orbit
