module

public import Bost.Criterion.Universal.MeyerMoritaCore
public import Bost.Criterion.Universal.CompactStabilityFunctor

@[expose] public noncomputable section
open CategoryTheory TopologicalSpace

namespace Bost.Criterion.Universal
open KK Statement Analytic

universe u v w w'
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {D : Type w'} [Category.{w} D] [Preadditive D] {F : StarObj.{u} 𝕜 G ⥤ D}
  (hH : HomotopyInvariant F) (hS : Stable F)
  [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]

set_option backward.isDefEq.respectTransparency false

include hS in
omit [Preadditive D] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] in
theorem stable_stabilizedModuleCorners : StabilizedModuleCorners F where
  fixed E _ _ V hv := scalarCorner_map_isIso hS E V hv
  inclusion E _ _ V W i hi := scalarInclusion_map_isIso hS E V W i hi

include hH hS in
omit [Preadditive D] in
theorem stable_moritaStable : MoritaStable F :=
  stabilized_module_moritaStable hH (stable_stabilizedModuleCorners hS)

end Bost.Criterion.Universal
