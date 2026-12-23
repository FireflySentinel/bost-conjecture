module

public import Bost.CoefficientAssembly.CrossedCompactReduction
public import Bost.CoefficientAssembly.SystemMap

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology.Homotopy
open Bost.Spec Bost.TopK Bost.Telescope GenLoop

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}
  {ι κ τ N : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

variable (α) (H : Subgroup G) (x : Proper.Simplex H)

theorem extendCrossedProj_bott (v : Euclid (B 𝕜))
    (p : CrossedProjections (α.restrict H.subtype) (Proper.Simplex H) ι) :
    extendCrossedProj α H (crossedBott v p) = crossedBott v (extendCrossedProj α H p) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    refine Prod.ext ?_ (onStructure (continuousSubgroupInclusion α H) v p.val.2)
    funext i
    dsimp only [extendPositioned, crossedBottPositioned, bottPositioned, embedPositioned, Function.comp_apply]
    rcases interleave (Next 𝕜 ι) (Next 𝕜 ι) i with (k | k) <;>
      rcases k with (k | k) <;> rfl

def subgroupSystemMap (y : Proper.Simplex G) :
    BottSystem.CoeffMap (continuousSubgroupInclusion α H)
      (crossedSystem (α.restrict H.subtype) x) (crossedSystem α y) where
  stage _ := extendCrossedProj α H
  continuous_stage _ := continuous_extendCrossedProj α H
  stage_base _ := extendCrossedProj_base α H x y
  stage_bott _ := extendCrossedProj_bott α H
  stage_forget _ := crossedUnposition_extend α H

end Bost.CoefficientAssembly
