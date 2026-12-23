module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Bost.Almost

universe v₁ v₂ u₁ u₂

theorem map_comp_eq_zero_of_induced {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
    {K : Type u₂} [Category.{v₂} K] [HasZeroMorphisms K]
    (T : C ⥤ C) (R : C ⥤ K) (S : K ⥤ K) (I : K ⥤ C)
    [S.PreservesZeroMorphisms] [I.PreservesZeroMorphisms]
    {U P N : C} (η : U ⟶ P) (d : P ⟶ U) (hN : IsZero (R.obj N))
    (e : T.obj P ≅ I.obj (S.obj (R.obj N))) :
    T.map (η ≫ d) = 0 := by
  rw [T.map_comp, (((I.map_isZero (S.map_isZero hN)).of_iso e).eq_zero_of_tgt (T.map η)),
    zero_comp]

end Bost.Almost
