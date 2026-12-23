module

public import Bost.Criterion.Localizing
public import Bost.MeyerNest.Localizing

@[expose] public section

namespace Bost.Criterion

open CategoryTheory Limits Pretriangulated

variable {C E : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCountableCoproducts C]
  [Category E] [Abelian E]

theorem isLocalizing_isoLocus {F R : C ⥤ E} [F.IsHomological] [R.IsHomological] (η : F ⟶ R)
    (hF : ∀ (J : Type) [Countable J], PreservesColimitsOfShape (Discrete J) F)
    (hR : ∀ (J : Type) [Countable J], PreservesColimitsOfShape (Discrete J) R) :
    MeyerNest.IsLocalizing (isoLocus η) where
  isClosedUnderIsomorphisms := inferInstance
  isTriangulated := inferInstance
  coproducts J _ X hX :=
    have := hF J
    have := hR J
    isoLocus_of_isColimit η (colimit.isColimit (Discrete.functor X)) (fun j => hX j.as)

theorem localizingClosure_le_isoLocus {F R : C ⥤ E} [F.IsHomological] [R.IsHomological]
    (η : F ⟶ R)
    (hF : ∀ (J : Type) [Countable J], PreservesColimitsOfShape (Discrete J) F)
    (hR : ∀ (J : Type) [Countable J], PreservesColimitsOfShape (Discrete J) R)
    (S : ObjectProperty C) (hS : ∀ X, S X → ∀ n : ℤ, IsIso (η.app (X⟦n⟧))) :
    MeyerNest.localizingClosure S ≤ isoLocus η :=
  MeyerNest.localizingClosure_le (isLocalizing_isoLocus η hF hR) hS

omit [HasCountableCoproducts C] in
theorem isIso_assembly_of_dirac {Ktop F R : C ⥤ E} [F.IsHomological]
    (i : F ⟶ R) (μ₁ : Ktop ⟶ F) (μᵣ : Ktop ⟶ R) (hfac : μ₁ ≫ i = μᵣ)
    (T : Triangle C) (hT : T ∈ distTriang C)
    (hN : ∀ n : ℤ, IsZero (F.obj (T.obj₃⟦n⟧)))
    [IsIso (Ktop.map T.mor₁)] [IsIso (μᵣ.app T.obj₁)] [IsIso (i.app T.obj₁)] :
    IsIso (μ₁.app T.obj₂) := by
  have := isIso_map_mor₁ T hT hN
  exact isIso_app_of_factor i μ₁ μᵣ hfac T.mor₁

theorem isIso_assembly {Ktop F R : C ⥤ E} [F.IsHomological] [R.IsHomological]
    (hF : ∀ (J : Type) [Countable J], PreservesColimitsOfShape (Discrete J) F)
    (hR : ∀ (J : Type) [Countable J], PreservesColimitsOfShape (Discrete J) R)
    (i : F ⟶ R) (μ₁ : Ktop ⟶ F) (μᵣ : Ktop ⟶ R) (hfac : μ₁ ≫ i = μᵣ)
    (S W : ObjectProperty C) (hS : ∀ X, S X → ∀ n : ℤ, IsIso (i.app (X⟦n⟧)))
    (hW : ∀ X, W X → ∀ n : ℤ, IsZero (F.obj (X⟦n⟧)))
    (hBC : ∀ X, MeyerNest.localizingClosure S X → IsIso (μᵣ.app X))
    (dirac : ∀ X : C, ∃ (T : Triangle C) (_ : T ∈ distTriang C) (_ : T.obj₂ = X),
      MeyerNest.localizingClosure S T.obj₁ ∧ W T.obj₃ ∧ IsIso (Ktop.map T.mor₁))
    (X : C) : IsIso (μ₁.app X) := by
  obtain ⟨T, hT, rfl, hL, hW', hK⟩ := dirac X
  have := hBC _ hL
  have := localizingClosure_le_isoLocus i hF hR S hS _ hL 0
  have : IsIso (i.app T.obj₁) :=
    isIso_app_of_iso i ((shiftFunctorZero C ℤ).app T.obj₁) this
  exact isIso_assembly_of_dirac i μ₁ μᵣ hfac T hT (hW _ hW')

end Bost.Criterion
