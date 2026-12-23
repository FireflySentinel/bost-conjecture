module

public import Definitions.Analytic.HilbertModuleCompact

public import Bost.Analytic.HilbertModule
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public noncomputable section

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace 𝕜 B] (M : HilbertModule 𝕜 B)

@[simp] theorem rankOne_apply (x y z : M.V) : M.rankOne x y z = M.right (M.inner y z) x := rfl

theorem isAdjoint_rankOne (x y : M.V) : M.IsAdjoint (M.rankOne x y) (M.rankOne y x) := by
  intro z w
  rw [M.rankOne_apply, M.rankOne_apply, M.inner_right_left, M.inner_star, M.inner_right]

theorem rankOne_mem_compact (x y : M.V) : M.rankOne x y ∈ M.compactOperators :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x, y), rfl⟩)

theorem isClosed_compactOperators : IsClosed (M.compactOperators : Set (M.V →L[𝕜] M.V)) :=
  Submodule.isClosed_topologicalClosure _

theorem mapsTo_compact {D : Type*} [NonUnitalNormedRing D] [StarRing D] [CStarRing D]
    [NormedSpace 𝕜 D] (N : HilbertModule 𝕜 D)
    (f : (M.V →L[𝕜] M.V) →L[𝕜] (N.V →L[𝕜] N.V))
    (h : ∀ x y, f (M.rankOne x y) ∈ N.compactOperators) :
    Set.MapsTo f M.compactOperators N.compactOperators := by
  let F := Submodule.span 𝕜 (Set.range fun p : M.V × M.V => M.rankOne p.1 p.2)
  change closure (F : Set (M.V →L[𝕜] M.V)) ⊆ (fun z => f z) ⁻¹' (N.compactOperators : Set _)
  apply closure_minimal _ (N.isClosed_compactOperators.preimage f.continuous)
  intro z hz
  change f z ∈ N.compactOperators
  change z ∈ Submodule.span 𝕜 (Set.range fun p : M.V × M.V => M.rankOne p.1 p.2) at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hz
    exact h x y
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using N.compactOperators.add_mem hx hy
  | smul r x _ hx => simpa only [map_smul] using N.compactOperators.smul_mem r hx

variable [StarModule 𝕜 B]

theorem adjointable_mul_rankOne (T : M.adjointable) (x y : M.V) :
    T.val * M.rankOne x y = M.rankOne (T.val x) y := by
  ext z
  change T.val (M.rankOne x y z) = M.rankOne (T.val x) y z
  simp only [M.rankOne_apply, (M.isAdjoint_star T).rightLinear]

theorem rankOne_mul_adjointable (T : M.adjointable) (x y : M.V) :
    M.rankOne x y * T.val = M.rankOne x ((star T).val y) := by
  ext z
  change M.rankOne x y (T.val z) = M.rankOne x ((star T).val y) z
  rw [M.rankOne_apply, M.rankOne_apply, (M.isAdjoint_star T).symm]

theorem adjointable_mul_mem_compact (T : M.adjointable) {S : M.V →L[𝕜] M.V}
    (h : S ∈ M.compactOperators) : T.val * S ∈ M.compactOperators :=
  M.mapsTo_compact M (ContinuousLinearMap.mul 𝕜 (M.V →L[𝕜] M.V) T.val)
    (fun x y => by
      change T.val * M.rankOne x y ∈ M.compactOperators
      rw [M.adjointable_mul_rankOne]
      exact M.rankOne_mem_compact _ _) h

theorem mul_adjointable_mem_compact (T : M.adjointable) {S : M.V →L[𝕜] M.V}
    (h : S ∈ M.compactOperators) : S * T.val ∈ M.compactOperators :=
  M.mapsTo_compact M ((ContinuousLinearMap.mul 𝕜 (M.V →L[𝕜] M.V)).flip T.val)
    (fun x y => by
      change M.rankOne x y * T.val ∈ M.compactOperators
      rw [M.rankOne_mul_adjointable]
      exact M.rankOne_mem_compact _ _) h

end Bost.Analytic.HilbertModule
