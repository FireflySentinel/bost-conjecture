module

public import Bost.Criterion.Universal.HilbertTensor

@[expose] public noncomputable section
open scoped InnerProductSpace

namespace Bost.Criterion.Universal

open Analytic Statement KK RealCStar

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]


theorem scalar_rankOne_tmul (v w z : H) (a b d : B) :
    (hilb (𝕜 := 𝕜) B H).rankOne (tmul (𝕜 := 𝕜) B H v a) (tmul (𝕜 := 𝕜) B H w b)
      (tmul (𝕜 := 𝕜) B H z d) = tmul (𝕜 := 𝕜) B H v (a*(inner 𝕜 w z • (star b*d))) := by
  rw [HilbertModule.rankOne_apply,inner_tmul,right_tmul_eq]

theorem HilbertTensor.rankOne_tmul (M : HilbertModule 𝕜 B) (v w z : H) (a b d : M.V) :
    (HilbertTensor.hilb M H).rankOne (HilbertTensor.tmul M H v a) (HilbertTensor.tmul M H w b)
      (HilbertTensor.tmul M H z d) = HilbertTensor.tmul M H v (M.right (inner 𝕜 w z • M.inner b d) a) := by
  rw [HilbertModule.rankOne_apply,HilbertTensor.inner_tmul,HilbertTensor.right_tmul_eq]

end Bost.Criterion.Universal
