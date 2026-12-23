module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

@[expose] public section

namespace Bost.MeyerNest

open CategoryTheory Limits Pretriangulated ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCountableCoproducts C]

def IsClosedUnderCountableCoproducts (P : ObjectProperty C) : Prop :=
  ∀ (J : Type) [Countable J] (X : J → C), (∀ j, P (X j)) → P (∐ X)

structure IsLocalizing (P : ObjectProperty C) : Prop where
  isClosedUnderIsomorphisms : P.IsClosedUnderIsomorphisms
  isTriangulated : P.IsTriangulated
  coproducts : IsClosedUnderCountableCoproducts P

def localizingClosure (S : ObjectProperty C) : ObjectProperty C :=
  fun X => ∀ P : ObjectProperty C, IsLocalizing P → S ≤ P → P X

lemma le_localizingClosure (S : ObjectProperty C) : S ≤ localizingClosure S :=
  fun _ hX _ _ hS => hS _ hX

lemma localizingClosure_le {S P : ObjectProperty C} (hP : IsLocalizing P) (h : S ≤ P) :
    localizingClosure S ≤ P :=
  fun _ hX => hX P hP h

lemma localizingClosure_mono {S S' : ObjectProperty C} (h : S ≤ S') :
    localizingClosure S ≤ localizingClosure S' :=
  fun _ hX P hP hS' => hX P hP (h.trans hS')

lemma IsLocalizing.prop_of_iso {P : ObjectProperty C} (hP : IsLocalizing P) {X Y : C}
    (e : X ≅ Y) (hX : P X) : P Y :=
  hP.isClosedUnderIsomorphisms.of_iso e hX

lemma IsLocalizing.prop_zero {P : ObjectProperty C} (hP : IsLocalizing P) {X : C}
    (hX : IsZero X) : P X := by
  have := hP.isClosedUnderIsomorphisms
  have := hP.isTriangulated
  exact P.prop_of_isZero hX

lemma IsLocalizing.prop_shift {P : ObjectProperty C} (hP : IsLocalizing P) {X : C}
    (hX : P X) (n : ℤ) : P (X⟦n⟧) := by
  have := hP.isTriangulated
  exact P.le_shift n X hX

lemma IsLocalizing.ext₂ {P : ObjectProperty C} (hP : IsLocalizing P) (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : P T.obj₁) (h₃ : P T.obj₃) : P T.obj₂ := by
  have := hP.isClosedUnderIsomorphisms
  have := hP.isTriangulated
  exact P.ext_of_isTriangulatedClosed₂ T hT h₁ h₃

lemma IsLocalizing.ext₃ {P : ObjectProperty C} (hP : IsLocalizing P) (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : P T.obj₁) (h₂ : P T.obj₂) : P T.obj₃ := by
  have := hP.isClosedUnderIsomorphisms
  have := hP.isTriangulated
  exact P.ext_of_isTriangulatedClosed₃ T hT h₁ h₂

lemma IsLocalizing.ext₁ {P : ObjectProperty C} (hP : IsLocalizing P) (T : Triangle C)
    (hT : T ∈ distTriang C) (h₂ : P T.obj₂) (h₃ : P T.obj₃) : P T.obj₁ := by
  have := hP.isClosedUnderIsomorphisms
  have := hP.isTriangulated
  exact P.ext_of_isTriangulatedClosed₁ T hT h₂ h₃

lemma IsLocalizing.sigma {P : ObjectProperty C} (hP : IsLocalizing P) {J : Type*} [Countable J]
    (X : J → C) (hX : ∀ j, P (X j)) : P (∐ X) := by
  have : Countable (Shrink.{0} J) := Countable.of_equiv _ (equivShrink.{0} J)
  have h := hP.coproducts (Shrink.{0} J) (X ∘ (equivShrink.{0} J).symm) (fun j => hX _)
  exact hP.prop_of_iso (Sigma.reindex (equivShrink.{0} J).symm X) h

lemma isLocalizing_localizingClosure (S : ObjectProperty C) :
    IsLocalizing (localizingClosure S) where
  isClosedUnderIsomorphisms := ⟨fun e hX P hP hS => hP.prop_of_iso e (hX P hP hS)⟩
  isTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, fun _ hP _ => hP.prop_zero (isZero_zero C)⟩
      isStableUnderShiftBy := fun n =>
        ⟨fun _ hX P hP hS => hP.prop_shift (hX P hP hS) n⟩
      ext₂' := fun T hT h₁ h₃ =>
        ObjectProperty.le_isoClosure _ _ (fun P hP hS => hP.ext₂ T hT (h₁ P hP hS) (h₃ P hP hS)) }
  coproducts := fun _ _ X hX P hP hS => hP.coproducts _ X (fun j => hX j P hP hS)

lemma isLocalizing_leftOrthogonal (N : ObjectProperty C) [N.IsStableUnderShift ℤ] :
    IsLocalizing N.leftOrthogonal where
  isClosedUnderIsomorphisms := inferInstance
  isTriangulated := inferInstance
  coproducts := fun _ _ X hX Y f hY => Sigma.hom_ext _ _ (fun j => by
    rw [comp_zero]
    exact hX j _ hY)

lemma localizingClosure_le_leftOrthogonal {S N : ObjectProperty C} [N.IsStableUnderShift ℤ]
    (h : S ≤ N.leftOrthogonal) : localizingClosure S ≤ N.leftOrthogonal :=
  localizingClosure_le (isLocalizing_leftOrthogonal N) h

end Bost.MeyerNest
