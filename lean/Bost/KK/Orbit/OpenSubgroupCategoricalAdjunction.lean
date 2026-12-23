module

public import Bost.KK.Orbit.OpenSubgroupFunctor
public import Mathlib.CategoryTheory.Adjunction.Limits

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Bost.KK.Orbit

universe u v w w'

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] (U : OpenSubgroup G)


def inductionAdjunction : indFunctor.{u} U (𝕜 := 𝕜) ⊣ KK.res.{u} (𝕜 := 𝕜) U.toSubgroup := Adjunction.mkOfHomEquiv {
  homEquiv X Y := (adjunction U X Y).toEquiv
  homEquiv_naturality_left_symm := by
    intro X' X Y f g
    change (X ⟶ Y.res U.toSubgroup) at g
    change induction U X' Y (f ≫ g) = indKKMap U f ≫ induction U X Y g
    apply (adjunction U X' Y).injective
    change restriction U X' Y (induction U X' Y (f ≫ g)) =
      restriction U X' Y (indKKMap U f ≫ induction U X Y g)
    erw [restriction_induction,restriction,Functor.map_comp,← Category.assoc]
    have hf := restriction_indKKMap U f
    change ofHom (baseInclude U X') ≫ (KK.res U.toSubgroup).map (indKKMap U f) =
      f ≫ ofHom (baseInclude U X) at hf
    erw [hf,Category.assoc]
    congr 1
    exact (restriction_induction U X Y g).symm
  homEquiv_naturality_right := by
    intro X Y Z f g
    change (indObj U X ⟶ Y) at f
    change restriction U X Z (f ≫ g) = restriction U X Y f ≫ (KK.res U.toSubgroup).map g
    unfold restriction
    erw [Functor.map_comp,Category.assoc]
    rfl }

instance indFunctorPreservesColimits : PreservesColimitsOfSize.{w,w'} (indFunctor.{u} U (𝕜 := 𝕜)) :=
  (inductionAdjunction (𝕜 := 𝕜) U).leftAdjoint_preservesColimits

end Bost.KK.Orbit
