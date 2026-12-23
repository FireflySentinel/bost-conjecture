module

public import Bost.Analytic.KasparovPathAction
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.Analytic

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [ContinuousStar B]

def sectionEvaluationStarHom (t : I) : C(I, B) →⋆ₙₐ[𝕜] B where
  toFun f := f t
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

theorem continuous_sectionEvaluationStarHom :
    Continuous fun p : I × C(I, B) => sectionEvaluationStarHom (𝕜 := 𝕜) p.1 p.2 :=
  continuous_eval.comp (continuous_snd.prodMk continuous_fst)

theorem sectionEvaluationStarHom_equivariant (β : IsometricAction 𝕜 G B) (t : I) (g : G) (a : C(I, B)) :
    sectionEvaluationStarHom (𝕜 := 𝕜) t ((sectionAction (J := I) β) g a) =
      β g (sectionEvaluationStarHom (𝕜 := 𝕜) t a) := rfl

end Bost.Analytic
