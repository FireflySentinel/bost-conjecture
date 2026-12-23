module

public import Bost.Analytic.HilbertModuleCompactSeparable
public import Bost.LocallyCompact.KasparovCycle

@[expose] public noncomputable section

namespace Bost.Analytic.HilbertModule

open ContinuousLinearMap TopologicalSpace Set

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [StarRing B] [CStarRing B] [StarModule 𝕜 B] (M : HilbertModule 𝕜 B)

omit [StarModule 𝕜 B] in
theorem separableSpace_of_generalCountablyGenerated [SeparableSpace B] (hM : M.CountablyGenerated) :
    SeparableSpace M.V := by
  obtain ⟨v,hv⟩ := hM
  let S : ℕ → Set M.V := fun n => range fun b : B => M.right b (v n)
  have hs (n : ℕ) : IsSeparable (S n) := by
    change IsSeparable (range (M.right.flip (v n)))
    rw [← image_univ]
    exact (isSeparable_univ_iff.mpr inferInstance).image (M.right.flip (v n)).continuous
  have hS : (⋃ n, S n) = {z : M.V | ∃ n b, M.right b (v n) = z} := by
    ext z
    simp only [S, mem_iUnion, mem_range, mem_ofPred_eq]
  have hd : Dense (Submodule.span 𝕜 (⋃ n, S n) : Set M.V) := hS.symm ▸ hv
  have hsep := (IsSeparable.iUnion hs).span (R := 𝕜)
  have hwhole : IsSeparable (univ : Set M.V) := hd.closure_eq ▸ hsep.closure
  exact isSeparable_univ_iff.mp hwhole

theorem continuous_generalAdjointableRankOne_pair : Continuous fun p : M.V × M.V => M.adjointableRankOne p.1 p.2 := by
  let F := ContinuousLinearMap.compL 𝕜 M.V B M.V
  have h : Continuous fun p : M.V × M.V => (M.right.flip p.1).comp (M.innerCLM p.2) :=
    (F.continuous.comp (M.right.flip.continuous.comp continuous_fst)).clm_apply
      (M.pairingCLM.continuous.comp continuous_snd)
  exact h.subtype_mk fun p => (M.adjointableRankOne p.1 p.2).property

theorem compacts_isSeparable [SeparableSpace M.V] : IsSeparable {S : M.adjointable | S.val ∈ M.compactOperators} := by
  have h := (isSeparable_range (M.continuous_generalAdjointableRankOne_pair)).span (R := 𝕜) |>.closure
  refine h.mono ?_
  intro x hx
  exact (M.mem_closure_adjointableRankOne x).mpr hx

end Bost.Analytic.HilbertModule
