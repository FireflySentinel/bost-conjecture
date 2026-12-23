module

public import Bost.Analytic.NonUnitalKFunctoriality
public import Bost.Analytic.KHomotopy

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.KTheory

open Bost.Analytic

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {E R : Type*} [NonUnitalNormedRing E] [NormedSpace 𝕜 E] [IsScalarTower 𝕜 E E]
    [SMulCommClass 𝕜 E E] [NonUnitalNormedRing R] [NormedSpace 𝕜 R] [IsScalarTower 𝕜 R R]
    [SMulCommClass 𝕜 R R]

theorem nonUnitalKComparisonMap_homotopy (H : I → E →ₙₐ[𝕜] R)
    (hH : Continuous fun z : I × E => H z.1 z.2) (h0 : Continuous (H 0))
    (h1 : Continuous (H 1)) (j : ℤ) :
    nonUnitalKComparisonMap (H 0) h0 j = nonUnitalKComparisonMap (H 1) h1 j := by
  exact nonUnitalK_map_eq_of_algHomotopy H hH j

theorem subsingleton_of_contractible (H : I → E →ₙₐ[𝕜] E)
    (hH : Continuous fun z : I × E => H z.1 z.2) (h0 : H 0 = NonUnitalAlgHom.id 𝕜 E)
    (h1 : H 1 = 0) (j : ℤ) : Subsingleton (NonUnitalK 𝕜 («I» := E) j) := by
  have h := nonUnitalKComparisonMap_homotopy H hH
    (hH.comp (continuous_const.prodMk continuous_id))
    (hH.comp (continuous_const.prodMk continuous_id)) j
  have hi := nonUnitalKComparisonMap_congr j h0
    (hH.comp (continuous_const.prodMk continuous_id)) continuous_id
  have hz := nonUnitalKComparisonMap_congr j h1
    (hH.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hi' := nonUnitalKComparisonMap_id (𝕜 := 𝕜) (A := E) j continuous_id
  have hz' := nonUnitalKComparisonMap_zero (𝕜 := 𝕜) (A := E) (B := E) j
  have he := hi'.symm.trans (hi.symm.trans (h.trans (hz.trans hz')))
  exact ⟨fun x y => by
    have hx := DFunLike.congr_fun he x
    have hy := DFunLike.congr_fun he y
    exact hx.trans hy.symm⟩

end Bost.KTheory
