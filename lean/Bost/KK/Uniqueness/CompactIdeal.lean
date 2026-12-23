module

public import Bost.KK.Uniqueness.SelfAdjoint
public import Bost.KK.RealCStar.Quotient

@[expose] public noncomputable section

namespace Bost.KK.Uniqueness

open Analytic Statement

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]

def compactIdealReal (M : HilbertModule 𝕜 B) : RealCStar.ClosedStarIdeal M.adjointable where
  ideal := TwoSidedIdeal.mk' {T | T.val ∈ M.compactOperators}
    (by change (0 : M.V →L[𝕜] M.V) ∈ M.compactOperators; exact Submodule.zero_mem _)
    (by intro T S hT hS; change T.val+S.val ∈ M.compactOperators; exact Submodule.add_mem _ hT hS)
    (by intro T hT; change -T.val ∈ M.compactOperators; exact Submodule.neg_mem _ hT)
    (by intro T S hS; exact M.adjointable_mul_mem_compact T hS)
    (by intro T S hT; exact M.mul_adjointable_mem_compact S hT)
  star_mem := by
    intro T hT
    rw [TwoSidedIdeal.mem_mk'] at hT ⊢
    exact star_val_mem_compact M hT
  isClosed := by
    rw [TwoSidedIdeal.coe_mk']
    exact M.isClosed_compactOperators.preimage continuous_subtype_val

end Bost.KK.Uniqueness
