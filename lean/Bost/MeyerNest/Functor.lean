module

public import Bost.MeyerNest.Cellular
public import Mathlib.CategoryTheory.Triangulated.Functor

@[expose] public section

namespace Bost.MeyerNest

open CategoryTheory Category Limits Pretriangulated ZeroObject

universe v u v' u'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCountableCoproducts C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCountableCoproducts D]

def PreservesCountableCoproducts (F : C ⥤ D) : Prop :=
  ∀ (J : Type) [Countable J] (X : J → C), PreservesColimit (Discrete.functor X) F

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] in
omit [HasShift C ℤ] [Preadditive C] [HasShift D ℤ] [Preadditive D] in
lemma PreservesCountableCoproducts.iso {F : C ⥤ D} (hF : PreservesCountableCoproducts F)
    {J : Type} [Countable J] (X : J → C) : Nonempty (F.obj (∐ X) ≅ ∐ fun j => F.obj (X j)) := by
  have := hF J X
  exact ⟨PreservesCoproduct.iso F X⟩

variable (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

lemma isLocalizing_inverseImage (hF : PreservesCountableCoproducts F) {Q : ObjectProperty D}
    (hQ : IsLocalizing Q) : IsLocalizing (Q.inverseImage F) where
  isClosedUnderIsomorphisms := ⟨fun e hX => hQ.prop_of_iso (F.mapIso e) hX⟩
  isTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, hQ.prop_zero (F.map_isZero (isZero_zero C))⟩
      isStableUnderShiftBy := fun n =>
        ⟨fun X hX => hQ.prop_of_iso ((F.commShiftIso n).app X).symm (hQ.prop_shift hX n)⟩
      ext₂' := fun T hT h₁ h₃ =>
        ObjectProperty.le_isoClosure _ _ (hQ.ext₂ _ (F.map_distinguished T hT) h₁ h₃) }
  coproducts := fun J _ X hX => by
    obtain ⟨e⟩ := hF.iso X
    exact hQ.prop_of_iso e.symm (hQ.sigma _ hX)

lemma map_localizingClosure (hF : PreservesCountableCoproducts F) {S : ObjectProperty C}
    {S' : ObjectProperty D} (h : ∀ X, S X → localizingClosure S' (F.obj X)) {X : C}
    (hX : localizingClosure S X) : localizingClosure S' (F.obj X) :=
  localizingClosure_le (isLocalizing_inverseImage F hF (isLocalizing_localizingClosure S')) h X hX

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCountableCoproducts C] [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
    [Pretriangulated D] [HasCountableCoproducts D] in
omit [HasShift C ℤ] [Preadditive C] [HasShift D ℤ] [Preadditive D] in
lemma Detects.of_equiv {P U : C} {d : P ⟶ U} {P' U' : D} {d' : P' ⟶ U'} {A : C} {A' : D}
    (eP : (A ⟶ P) ≃ (A' ⟶ P')) (eU : (A ⟶ U) ≃ (A' ⟶ U'))
    (comm : ∀ g, eP g ≫ d' = eU (g ≫ d)) (h : Detects d A) : Detects d' A' := by
  have : (fun g : A' ⟶ P' => g ≫ d') = eU ∘ (fun g : A ⟶ P => g ≫ d) ∘ eP.symm := by
    funext g
    simp only [Function.comp_apply, ← comm, Equiv.apply_symm_apply]
  unfold Detects
  rw [this]
  exact eU.bijective.comp (h.comp eP.symm.bijective)

omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    [HasCountableCoproducts D] in
omit [HasShift D ℤ] [Preadditive D] in
lemma isIso_of_detects {P U : D} (f : P ⟶ U) (hP : Detects f P) (hU : Detects f U) :
    IsIso f := by
  obtain ⟨s, hs⟩ := hU.2 (𝟙 U)
  dsimp only at hs
  have h2 : f ≫ s = 𝟙 P := hP.1 (by dsimp only; rw [assoc, hs, comp_id, id_comp])
  exact ⟨⟨s, h2, hs⟩⟩

theorem isIso_map_of_detects (hF : PreservesCountableCoproducts F) {ι α : Type*} (R : ι → C)
    (W : α → D) {P U : C} (d : P ⟶ U) (hP : localizingClosure (ObjectProperty.ofObj R) P)
    (hR : ∀ i, localizingClosure (ObjectProperty.ofObj W) (F.obj (R i)))
    (hU : localizingClosure (ObjectProperty.ofObj W) (F.obj U))
    (htrans : ∀ a (n : ℤ), Detects (F.map d) ((W a)⟦n⟧)) : IsIso (F.map d) := by
  have hP' : localizingClosure (ObjectProperty.ofObj W) (F.obj P) :=
    map_localizingClosure F hF (by rintro _ ⟨i⟩; exact hR i) hP
  exact isIso_of_detects _ (detects_of_localizingClosure _ W htrans hP')
    (detects_of_localizingClosure _ W htrans hU)

end Bost.MeyerNest
