module

public import Bost.KK.Uniqueness.Module

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.KK.Orbit

open Analytic Uniqueness

variable {𝕜 : Type} [RCLike 𝕜] {B J : Type*} [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] (M N : HilbertModule 𝕜 B)
  (u u' : J → M.V) (v v' : J → N.V)

theorem mixed_combination_inner (h : ∀ i j, N.inner (v i) (v' j) = M.inner (u i) (u' j))
    (a b : J →₀ 𝕜) :
    N.inner (Finsupp.linearCombination 𝕜 v a) (Finsupp.linearCombination 𝕜 v' b) =
      M.inner (Finsupp.linearCombination 𝕜 u a) (Finsupp.linearCombination 𝕜 u' b) := by
  have hh (i : J) : N.inner (v i) (Finsupp.linearCombination 𝕜 v' b) =
      M.inner (u i) (Finsupp.linearCombination 𝕜 u' b) := by
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b c hb hc => rw [map_add,map_add,N.inner_add,M.inner_add,hb,hc]
    | single j r => rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,N.inner_smul,M.inner_smul,h]
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,N.inner_add_left,M.inner_add_left,ha,hb]
  | single i r => rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,N.inner_smul_left,M.inner_smul_left,hh]

variable {M N} (gen : J → M.V) (target : J → N.V)
  (hgen : Dense (Submodule.span 𝕜 (Set.range gen) : Set M.V))
  (S : M.V →L[𝕜] M.V)
  (h : ∀ i j, N.inner (target i) (target j) = M.inner (S (gen i)) (S (gen j)))

include h in
theorem creation_extension_bound (a : J →₀ 𝕜) :
    ‖Finsupp.linearCombination 𝕜 target a‖ ≤ ‖S‖ * ‖Finsupp.linearCombination 𝕜 gen a‖ := by
  have hh : Finsupp.linearCombination 𝕜 (S ∘ gen) a = S (Finsupp.linearCombination 𝕜 gen a) := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    | single j r => simp [Finsupp.linearCombination_single]
  have hn : ‖Finsupp.linearCombination 𝕜 target a‖ = ‖S (Finsupp.linearCombination 𝕜 gen a)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← N.inner_norm,← M.inner_norm,combination_inner M N (S ∘ gen) target h,hh]
  rw [hn]
  exact S.le_opNorm _

def creationExtension : M.V →L[𝕜] N.V :=
  LinearMap.extendOfNorm (Finsupp.linearCombination 𝕜 target) (Finsupp.linearCombination 𝕜 gen)

include hgen h in
theorem creationExtension_comb (a : J →₀ 𝕜) :
    creationExtension gen target (Finsupp.linearCombination 𝕜 gen a) =
      Finsupp.linearCombination 𝕜 target a :=
  LinearMap.extendOfNorm_eq (denseRange_combination M gen hgen) ⟨‖S‖,creation_extension_bound gen target S h⟩ a

include hgen h in
theorem creationExtension_gen (j : J) : creationExtension gen target (gen j) = target j := by
  simpa only [Finsupp.linearCombination_single,one_smul] using
    creationExtension_comb gen target hgen S h (Finsupp.single j (1 : 𝕜))

include hgen h in
theorem creationExtension_norm : ‖creationExtension gen target‖ ≤ ‖S‖ :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_combination M gen hgen) (norm_nonneg S)
    (creation_extension_bound gen target S h)

end Bost.KK.Orbit
