module

public import Bost.MeyerNest.Functor

@[expose] public section

namespace Bost.Amenable

open CategoryTheory Category Limits Pretriangulated ZeroObject Bost.MeyerNest

universe v u v' u'

theorem isZero_of_factor {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {U P N : C}
    (β : U ⟶ P) (α : P ⟶ U) (hβα : β ≫ α = 𝟙 U) (τ : C ⥤ C)
    (hτU : Nonempty (τ.obj U ≅ N)) (hτP : IsZero (τ.obj P)) : IsZero N := by
  obtain ⟨e⟩ := hτU
  refine IsZero.of_iso ?_ e.symm
  rw [IsZero.iff_id_eq_zero, ← τ.map_id, ← hβα, τ.map_comp, hτP.eq_of_src (τ.map α) 0,
    comp_zero]

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCountableCoproducts C]

theorem mem_localizingClosure_of_dirac (CI : ObjectProperty C) {P U N A : C} (D : P ⟶ U)
    (u : U ⟶ N) (w : N ⟶ P⟦(1 : ℤ)⟧) (hT : Triangle.mk D u w ∈ distTriang C)
    (hP : localizingClosure CI P) (σ : C ⥤ C) [σ.CommShift ℤ] [σ.IsTriangulated]
    (hσ : PreservesCountableCoproducts σ) (hσCI : ∀ X, CI X → localizingClosure CI (σ.obj X))
    (hσU : Nonempty (σ.obj U ≅ A)) (hσN : IsZero (σ.obj N)) : localizingClosure CI A := by
  obtain ⟨e⟩ := hσU
  have hT' := σ.map_distinguished _ hT
  have hiso : IsIso (σ.map D) :=
    (Triangle.isZero₃_iff_isIso₁ _ hT').1 hσN
  have hσP : localizingClosure CI (σ.obj P) := map_localizingClosure σ hσ hσCI hP
  exact (isLocalizing_localizingClosure CI).prop_of_iso (asIso (σ.map D) ≪≫ e) hσP

end Bost.Amenable
