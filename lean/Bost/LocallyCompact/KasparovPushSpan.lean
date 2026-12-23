module

public import Bost.KK.Uniqueness.Module

@[expose] public noncomputable section
open Set Topology TopologicalSpace Filter
open scoped Classical

namespace Bost.Analytic.ModuleSpan

open KK Statement

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {B C P : Type*}
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  (M : HilbertModule 𝕜 B) (N : HilbertModule 𝕜 C)
  (u : P → M.V) (v : P → N.V) (f : B →⋆ₙₐ[𝕜] C)
  (hu : Dense (Submodule.span 𝕜 (range u) : Set M.V)) (hf : ∀ b, ‖f b‖ ≤ ‖b‖)
  (h : ∀ i j, N.inner (v i) (v j) = f (M.inner (u i) (u j)))

include h in
theorem combination_inner (a b : P →₀ 𝕜) :
    N.inner (Finsupp.linearCombination 𝕜 v a) (Finsupp.linearCombination 𝕜 v b) =
      f (M.inner (Finsupp.linearCombination 𝕜 u a) (Finsupp.linearCombination 𝕜 u b)) := by
  have h₀ (i : P) : N.inner (v i) (Finsupp.linearCombination 𝕜 v b) =
      f (M.inner (u i) (Finsupp.linearCombination 𝕜 u b)) := by
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, N.inner_zero_right, M.inner_zero_right,map_zero]
    | add b d hb hd => rw [map_add, map_add, N.inner_add, M.inner_add, map_add, hb, hd]
    | single j r =>
      rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, N.inner_smul,
        M.inner_smul,map_smul, h i j]
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, N.inner_zero_left, M.inner_zero_left,map_zero]
  | add a d ha hd => rw [map_add, map_add, N.inner_add_left, M.inner_add_left,map_add, ha, hd]
  | single i r =>
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, N.inner_smul_left,
      M.inner_smul_left,map_smul, h₀]


def extend : M.V →L[𝕜] N.V :=
  LinearMap.extendOfNorm (Finsupp.linearCombination 𝕜 v) (Finsupp.linearCombination 𝕜 u)

include hu hf h in
theorem extend_combination (a : P →₀ 𝕜) :
    extend M N u v (Finsupp.linearCombination 𝕜 u a) = Finsupp.linearCombination 𝕜 v a := by
  refine LinearMap.extendOfNorm_eq (Uniqueness.denseRange_combination M u hu) ⟨1,fun x => ?_⟩ a
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← N.inner_norm,← M.inner_norm,combination_inner M N u v f h]
  exact hf _

include hu hf h in
theorem extend_apply (i : P) : extend M N u v (u i) = v i := by
  simpa only [Finsupp.linearCombination_single,one_smul] using
    extend_combination M N u v f hu hf h (Finsupp.single i (1 : 𝕜))

include hu hf h in
theorem extend_inner (x y : M.V) :
    N.inner (extend M N u v x) (extend M N u v y) = f (M.inner x y) := by
  let e := extend M N u v
  have hL : Continuous fun z : M.V × M.V => N.inner (e z.1) (e z.2) :=
    N.continuous_pairing.comp ((e.continuous.comp continuous_fst).prodMk
      (e.continuous.comp continuous_snd))
  have hR := (AddMonoidHomClass.continuous_of_bound f 1
    (fun b => by rw [one_mul]; exact hf b)).comp M.continuous_pairing
  exact (Uniqueness.denseRange_combination M u hu).induction_on₂ (isClosed_eq hL hR)
    (fun a b => by
      change N.inner (extend M N u v (Finsupp.linearCombination 𝕜 u a))
        (extend M N u v (Finsupp.linearCombination 𝕜 u b)) = _
      rw [extend_combination M N u v f hu hf h,extend_combination M N u v f hu hf h]
      exact combination_inner M N u v f h a b) x y

end Bost.Analytic.ModuleSpan
