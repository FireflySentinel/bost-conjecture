module

public import Bost.Criterion.Haar.ReducedUntwistSupport

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open KK Analytic Universal

universe u v
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (V : GHilbertSpace ℂ G) (X : Obj.{u} ℂ G)

set_option backward.isDefEq.respectTransparency true

local notation "α" => compactAction (stabilizationModule V X)
instance reducedUntwistActionContinuous : (α).StronglyContinuous := by
  let _ : (stabilizationModule V X).StronglyContinuous := moduleContinuous V X
  constructor
  intro a
  exact (((stabilizationModule V X).continuous_translate_compact a.property).subtype_mk _).subtype_mk _
instance reducedUntwistActionPreservesStar : (α).PreservesStar where
  map_star g a := by
    apply Subtype.ext
    apply Subtype.ext
    exact ((stabilizationModule V X).translate_isAdjoint g ((stabilizationModule V X).hilbert.isAdjoint_star a.val)).unique
      ((stabilizationModule V X).hilbert.isAdjoint_star ((stabilizationModule V X).translate g a.val))

end Bost.Criterion.Haar
