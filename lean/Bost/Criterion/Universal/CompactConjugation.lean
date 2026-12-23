module

public import Bost.KK.Uniqueness.Module

@[expose] public noncomputable section
open ContinuousLinearMap

namespace Bost.Criterion.Universal.CompactStabilization

open Analytic Statement KK KK.Uniqueness


section GenericConjugation
variable {𝕜 : Type} [RCLike 𝕜] {B : Type*}
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  {M N : HilbertModule 𝕜 B} (U : M.V ≃ₗᵢ[𝕜] N.V)
  (hI : ∀ x y, N.inner (U x) (U y) = M.inner x y)

omit [StarModule 𝕜 B] in
include hI in
theorem inner_symm_both (x y : N.V) :
    M.inner (U.symm x) (U.symm y) = N.inner x y :=
  (inner_symm_left U hI x (U.symm y)).trans (congrArg (N.inner x) (U.apply_symm_apply y))

def conjAdjHom : N.adjointable →⋆ₐ[𝕜] M.adjointable where
  toFun := conjAdj U hI
  map_zero' := Subtype.ext (map_zero (conjL U))
  map_one' := Subtype.ext (conjL_one U)
  map_add' S R := Subtype.ext (map_add (conjL U) S.val R.val)
  map_mul' S R := conjAdj_mul U hI S R
  commutes' r := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change U.symm (r • U x) = r • x
    rw [map_smul,U.symm_apply_apply]
  map_star' S := (star_conjAdj U hI S).symm

end GenericConjugation

end Bost.Criterion.Universal.CompactStabilization
