module

public import Bost.Analytic.HilbertModuleMixedCompact

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    [StarRing B] [CStarRing B] (L M N : HilbertModule 𝕜 B)

theorem postcomp_mixedCompact (T : M.V →L[𝕜] N.V)
    (hT : ∀ x b, T (M.right b x) = N.right b (T x))
    {R : L.V →L[𝕜] M.V} (hR : R ∈ L.mixedCompactOperators M) :
    T.comp R ∈ L.mixedCompactOperators N := by
  let F := ContinuousLinearMap.compL 𝕜 L.V M.V N.V T
  have hSpan : Submodule.span 𝕜 (Set.range fun p : M.V × L.V => L.mixedRankOne M p.1 p.2) ≤
      (L.mixedCompactOperators N).comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    have h : T.comp (L.mixedRankOne M x y) = L.mixedRankOne N (T x) y := by
      apply ContinuousLinearMap.ext
      exact fun z => hT x (L.inner y z)
    change T.comp (L.mixedRankOne M x y) ∈ L.mixedCompactOperators N
    rw [h]
    exact L.mixedRankOne_mem_compact N _ _
  exact closure_minimal hSpan ((Submodule.isClosed_topologicalClosure _).preimage F.continuous) hR

theorem precomp_mixedCompact (T : L.V →L[𝕜] M.V) (S : M.V →L[𝕜] L.V)
    (hT : ∀ x y, M.inner (T x) y = L.inner x (S y))
    {R : M.V →L[𝕜] N.V} (hR : R ∈ M.mixedCompactOperators N) :
    R.comp T ∈ L.mixedCompactOperators N := by
  let F := (ContinuousLinearMap.compL 𝕜 L.V M.V N.V).flip T
  have hSpan : Submodule.span 𝕜 (Set.range fun p : N.V × M.V => M.mixedRankOne N p.1 p.2) ≤
      (L.mixedCompactOperators N).comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    have h : (M.mixedRankOne N x y).comp T = L.mixedRankOne N x (S y) := by
      apply ContinuousLinearMap.ext
      intro z
      change N.right (M.inner y (T z)) x = N.right (L.inner (S y) z) x
      rw [← M.inner_star,← L.inner_star,hT]
    change (M.mixedRankOne N x y).comp T ∈ L.mixedCompactOperators N
    rw [h]
    exact L.mixedRankOne_mem_compact N _ _
  exact closure_minimal hSpan ((Submodule.isClosed_topologicalClosure _).preimage F.continuous) hR

variable [StarModule 𝕜 B]

theorem adjointable_postcomp_mixedCompact (T : N.adjointable)
    {R : L.V →L[𝕜] N.V} (hR : R ∈ L.mixedCompactOperators N) :
    T.val.comp R ∈ L.mixedCompactOperators N :=
  L.postcomp_mixedCompact N N T.val (N.isAdjoint_star T).rightLinear hR

theorem adjointable_precomp_mixedCompact (T : L.adjointable)
    {R : L.V →L[𝕜] N.V} (hR : R ∈ L.mixedCompactOperators N) :
    R.comp T.val ∈ L.mixedCompactOperators N :=
  L.precomp_mixedCompact L N T.val (star T).val (L.isAdjoint_star T) hR

end Bost.Analytic.HilbertModule
