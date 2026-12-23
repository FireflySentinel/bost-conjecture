module

public import Bost.CrossedProduct.Basic

@[expose] public section

noncomputable section

namespace Bost.Analytic

section NormEstimate

variable {𝕜 G A R : Type*} [NormedField 𝕜] [Group G] [Fintype G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [Norm R] {α : IsometricAction 𝕜 G A}
    (compare : CrossedProduct α → R)
    (hcoef : ∀ (a : CrossedProduct α) (g : G), ‖a g‖ ≤ ‖compare a‖)

include hcoef in
theorem finiteGroup_norm_le (a : CrossedProduct α) :
    ‖a‖ ≤ (Fintype.card G : ℝ) * ‖compare a‖ := by
  rw [CrossedProduct.norm_eq_tsum, tsum_fintype]
  calc
    ∑ g : G, ‖a g‖ ≤ ∑ _g : G, ‖compare a‖ := Finset.sum_le_sum (fun g _ => hcoef a g)
    _ = _ := by simp

end NormEstimate

section ClosedEmbedding

variable {𝕜 G A R : Type*} [NormedField 𝕜] [Group G] [Fintype G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [CompleteSpace A] [NormedAddCommGroup R]
    {α : IsometricAction 𝕜 G A} (compare : CrossedProduct α →+ R)
    (hc : UniformContinuous compare)
    (hcoef : ∀ (a : CrossedProduct α) (g : G), ‖a g‖ ≤ ‖compare a‖)

include hc hcoef in
theorem finiteGroupAddComparison_closedEmbedding : Topology.IsClosedEmbedding compare := by
  have h : AntilipschitzWith (Fintype.card G) compare :=
    AntilipschitzWith.of_le_mul_dist (fun a b => by
      simpa only [dist_eq_norm, map_sub, NNReal.coe_natCast] using
        finiteGroup_norm_le compare hcoef (a - b))
  exact h.isClosedEmbedding hc

end ClosedEmbedding

variable {𝕜 G A R : Type*} [NormedField 𝕜] [Group G] [Fintype G]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    [NormedRing R] [NormedAlgebra 𝕜 R] {α : IsometricAction 𝕜 G A}
    (compare : CrossedProduct α →A[𝕜] R)
    (hcoef : ∀ (a : CrossedProduct α) (g : G), ‖a g‖ ≤ ‖compare a‖)

include hcoef in
theorem finiteGroupComparison_closedEmbedding : Topology.IsClosedEmbedding compare :=
  finiteGroupAddComparison_closedEmbedding compare.toAlgHom.toAddMonoidHom
    compare.toContinuousLinearMap.uniformContinuous hcoef

variable (hd : DenseRange compare)

def finiteGroupComparison : CrossedProduct α ≃ₐ[𝕜] R :=
  AlgEquiv.ofBijective compare.toAlgHom
    ⟨(finiteGroupComparison_closedEmbedding compare hcoef).isEmbedding.injective, by
      intro r
      exact (finiteGroupComparison_closedEmbedding compare hcoef).isClosed_range.closure_subset
        (hd r)⟩

theorem finiteGroupComparison_continuous_symm :
    Continuous (finiteGroupComparison compare hcoef hd).symm := by
  apply (finiteGroupComparison_closedEmbedding compare hcoef).isEmbedding.continuous_iff.mpr
  have h : compare ∘ (finiteGroupComparison compare hcoef hd).symm = id :=
    funext (finiteGroupComparison compare hcoef hd).apply_symm_apply
  rw [h]
  exact continuous_id

end Bost.Analytic
