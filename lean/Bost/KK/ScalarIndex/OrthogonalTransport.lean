module

public import Bost.KK.ScalarIndex.ProjectionCycle
public import Bost.KK.Uniqueness.Module

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar Uniqueness

variable {𝕜 : Type} {B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  {M N : HilbertModule 𝕜 B} (U : M.V ≃ₗᵢ[𝕜] N.V)
  (hI : ∀ x y, N.inner (U x) (U y) = M.inner x y)

def conjAdjRingHom : N.adjointable →+* M.adjointable where
  toFun := conjAdj U hI
  map_zero' := Subtype.ext (map_zero (conjL U))
  map_add' S T := Subtype.ext (map_add (conjL U) S.val T.val)
  map_mul' := conjAdj_mul U hI
  map_one' := Subtype.ext (conjL_one U)

theorem conjAdj_orthogonal (p : N.adjointable) (hp : IsUnit (idempotentSymmetric p)) :
    conjAdj U hI (orthogonalIdempotent p) = orthogonalIdempotent (conjAdj U hI p) :=
  map_orthogonalIdempotent (conjAdjRingHom U hI) (fun S => (star_conjAdj U hI S).symm) p hp

end Bost.KK.ScalarIndex
