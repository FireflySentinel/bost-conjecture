module

public import Bost.KK.Coproduct.Universal
public import Bost.KK.Pullback
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

@[expose] public noncomputable section

namespace Bost.KK.Coproduct

open CategoryTheory CategoryTheory.Limits

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  {𝕜 : Type} [RCLike 𝕜] (K : Subgroup G) [LocallyCompactSpace K]
  {ι : Type} [Countable ι]

theorem res_preserves (X : ι → Obj.{u} 𝕜 G) :
    PreservesColimit (Discrete.functor X) (res K) := by
  apply preservesColimit_of_preserves_colimit_cocone (isColimit X)
  apply (isColimitMapCoconeCofanMkEquiv (res K) X (fun i => ofHom (ιHom X i))).symm.toFun
  have h : (fun i => (res K).map (ofHom (ιHom X i))) =
      (fun i => ofHom (ιHom (fun k => (X k).res K) i)) := by
    funext i
    exact pullback_map_ofHom K.subtype continuous_subtype_val (ιHom X i)
  rw [h]
  exact isColimit (fun i => (X i).res K)

theorem restriction_preserves :
    PreservesColimitsOfShape (Discrete ι) (res.{u} (𝕜 := 𝕜) K) := by
  have : ∀ X : ι → Obj.{u} 𝕜 G, PreservesColimit (Discrete.functor X) (res K) := res_preserves K
  exact preservesColimitsOfShape_of_discrete _

end Bost.KK.Coproduct
