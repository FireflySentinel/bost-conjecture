module

public import Bost.KK.Coproduct.Compact
public import Bost.LocallyCompact.HaarDescentCompactKernel

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (c : ∀ i, (X i).Cycle Y)

local notation "A" => GAlgebra.carrier (Obj.alg (obj X))
local notation "M" => carriers c
local notation "H" => moduleSum M
local notation "W" => equivariant (modules c)

variable {K : ℝ} (hK : 0 ≤ K) (hF : ∀ i, ‖(c i).operator‖ ≤ K)

local notation "F" => op c hK hF

theorem defect_bound (g : G) (a b : A) :
    dist (defect c hK hF g a) (defect c hK hF g b) ≤
      (2 * ‖(F).val‖ + 1) * dist a b := by
  rw [dist_eq_norm, dist_eq_norm, defect, defect, ← mul_sub, ← map_sub]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ (representation_bound c _)
    (norm_nonneg _) (by positivity))
  refine (norm_sub_le _ _).trans ?_
  rw [two_mul]
  exact (add_le_add ((W).norm_translateMap_apply_le g _) le_rfl).trans
    (le_add_of_nonneg_right zero_le_one)

theorem continuous_defect (a : A) : Continuous fun g => defect c hK hF g a := by
  refine finite_induction (X := X) (Q := fun b => Continuous fun g => defect c hK hF g b)
    (closed_continuous (defect c hK hF) _ (by positivity) (defect_bound c hK hF)) ?_ a
  intro b s hs
  have he : (fun g => defect c hK hF g b) =
      fun g => ∑ i ∈ s, block M i (componentDefect c g i ((πHom X i).toHom b)) := by
    funext g
    refine finite_blocks M _ _ (defect_inj c hK hF g b) s ?_
    intro i hi
    rw [hs i hi]
    simp [componentDefect]
  rw [he]
  exact continuous_finsetSum _ fun i _ =>
    (block M i).continuous.comp ((c i).continuous_equivariance_defect _)

def cycle : (obj X).Cycle Y where
  E := W
  countablyGenerated := countablyGenerated M fun i => (c i).countablyGenerated
  grading := grade c
  grading_star := grade_star c
  grading_square := grade_square c
  grading_equivariant := grade_equivariant c
  representation := representation c
  representation_star := representation_star c
  representation_bound := representation_bound c
  representation_even := even c
  representation_equivariant := representation_equivariant c
  operator := F
  operator_odd := op_odd c hK hF
  compact_commutator := compact_commutator c hK hF
  compact_square := compact_square c hK hF
  compact_adjoint := compact_adjoint c hK hF
  compact_equivariance := compact_equivariance c hK hF
  continuous_domain := (obj X).continuous
  continuous_codomain := Y.continuous
  continuous_module := by
    let : ∀ i, (modules c i).StronglyContinuous := fun i => (c i).continuous_module
    exact stronglyContinuous (modules c)
  continuous_equivariance_defect := continuous_defect c hK hF

theorem cycle_selfAdjoint (h : ∀ i, star (c i).operator = (c i).operator) :
    star (cycle c hK hF).operator = (cycle c hK hF).operator := by
  change star F = F
  apply Subtype.ext
  apply ext M
  intro i x
  rw [star_op_inj, op_inj, h]

end Bost.KK.Coproduct
