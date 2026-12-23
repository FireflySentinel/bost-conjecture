module

public import Definitions.Analytic.HilbertModuleMixedCompact

public import Bost.Analytic.HilbertModuleComplete

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
    (M N : HilbertModule 𝕜 B)

@[simp] theorem mixedRankOne_apply (x : N.V) (y z : M.V) :
    M.mixedRankOne N x y z = N.right (M.inner y z) x := rfl

theorem mixedRankOne_mem_compact (x : N.V) (y : M.V) : M.mixedRankOne N x y ∈ M.mixedCompactOperators N :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x,y),rfl⟩)

variable [StarModule 𝕜 B]

theorem mixedRankOne_comp_adjointable (T : M.adjointable) (x : N.V) (y : M.V) :
    (M.mixedRankOne N x y).comp T.val = M.mixedRankOne N x ((star T).val y) := by
  ext z
  change N.right (M.inner y (T.val z)) x = N.right (M.inner ((star T).val y) z) x
  rw [(M.isAdjoint_star T).symm]

theorem adjointable_comp_mixedRankOne (T : N.adjointable) (x : N.V) (y : M.V) :
    T.val.comp (M.mixedRankOne N x y) = M.mixedRankOne N (T.val x) y := by
  ext z
  exact (N.isAdjoint_star T).rightLinear x (M.inner y z)

omit [StarModule 𝕜 B] in
theorem comp_compact_mem_mixedCompact (T : M.V →L[𝕜] N.V)
    (hT : ∀ x b, T (M.right b x) = N.right b (T x))
    {R : M.V →L[𝕜] M.V} (hR : R ∈ M.compactOperators) : T.comp R ∈ M.mixedCompactOperators N := by
  let L := ContinuousLinearMap.compL 𝕜 M.V M.V N.V T
  have hs : Submodule.span 𝕜 (Set.range fun p : M.V × M.V => M.rankOne p.1 p.2) ≤
      (M.mixedCompactOperators N).comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    have h : T.comp (M.rankOne x y) = M.mixedRankOne N (T x) y := by
      apply ContinuousLinearMap.ext
      exact fun z => hT x (M.inner y z)
    change T.comp (M.rankOne x y) ∈ M.mixedCompactOperators N
    rw [h]
    exact M.mixedRankOne_mem_compact N _ _
  exact closure_minimal hs ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) hR

omit [StarModule 𝕜 B] in
theorem compact_comp_mem_mixedCompact (T : M.V →L[𝕜] N.V) (S : N.V →L[𝕜] M.V)
    (h : ∀ x y, N.inner (T x) y = M.inner x (S y))
    {R : N.V →L[𝕜] N.V} (hR : R ∈ N.compactOperators) : R.comp T ∈ M.mixedCompactOperators N := by
  let L := (ContinuousLinearMap.compL 𝕜 M.V N.V N.V).flip T
  have hs : Submodule.span 𝕜 (Set.range fun p : N.V × N.V => N.rankOne p.1 p.2) ≤
      (M.mixedCompactOperators N).comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    have ha (z : M.V) : N.inner y (T z) = M.inner (S y) z := by
      simpa only [N.inner_star,M.inner_star] using congrArg star (h z y)
    have he : (N.rankOne x y).comp T = M.mixedRankOne N x (S y) := by
      apply ContinuousLinearMap.ext
      intro z
      change N.right (N.inner y (T z)) x = N.right (M.inner (S y) z) x
      rw [ha]
    change (N.rankOne x y).comp T ∈ M.mixedCompactOperators N
    rw [he]
    exact M.mixedRankOne_mem_compact N _ _
  exact closure_minimal hs ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) hR

end Bost.Analytic.HilbertModule
