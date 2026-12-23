module

public import Bost.MeyerNest.DiracAbstract

@[expose] public section

namespace Bost.MeyerNest

open CategoryTheory Category Limits Pretriangulated ZeroObject

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCountableCoproducts C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCountableCoproducts D]

structure HomTransfer (F : C ⥤ D) (W : D) (R : C) where
  e : ∀ Y : C, (W ⟶ F.obj Y) ≃ (R ⟶ Y)
  natural : ∀ {Y Y' : C} (g : Y ⟶ Y') (x : W ⟶ F.obj Y), e Y' (x ≫ F.map g) = e Y x ≫ g

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasCountableCoproducts C] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [HasCountableCoproducts D] in
lemma HomTransfer.detects {F : C ⥤ D} {W : D} {R : C} (t : HomTransfer F W R) {P U : C}
    {d : P ⟶ U} (h : Detects d R) : Detects (F.map d) W :=
  Detects.of_equiv (t.e P).symm (t.e U).symm
    (fun g => by
      apply (t.e U).injective
      rw [t.natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]) h

theorem isIso_map_of_transfer (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : PreservesCountableCoproducts F) {ι α : Type*} (R : ι → C) (W : α → D) {P U : C}
    (d : P ⟶ U) (hP : localizingClosure (ObjectProperty.ofObj R) P)
    (hR : ∀ i, localizingClosure (ObjectProperty.ofObj W) (F.obj (R i)))
    (hU : localizingClosure (ObjectProperty.ofObj W) (F.obj U))
    (htrans : ∀ a (n : ℤ), ∃ i, ∃ m : ℤ, Nonempty (HomTransfer F ((W a)⟦n⟧) ((R i)⟦m⟧)))
    (hd : ∀ i (m : ℤ), Detects d ((R i)⟦m⟧)) : IsIso (F.map d) := by
  refine isIso_map_of_detects F hF R W d hP hR hU (fun a n => ?_)
  obtain ⟨i, m, ⟨t⟩⟩ := htrans a n
  exact t.detects (hd i m)

theorem weakEquivalence_of_transfer {κ : Type w} (T : κ → Type u')
    [∀ L, Category.{v'} (T L)] [∀ L, HasZeroObject (T L)] [∀ L, HasShift (T L) ℤ]
    [∀ L, Preadditive (T L)] [∀ L (n : ℤ), (shiftFunctor (T L) n).Additive]
    [∀ L, Pretriangulated (T L)] [∀ L, HasCountableCoproducts (T L)]
    (F : ∀ L, C ⥤ T L) [∀ L, (F L).CommShift ℤ] [∀ L, (F L).IsTriangulated]
    (hF : ∀ L, PreservesCountableCoproducts (F L))
    {ι : Type*} (R : ι → C) (α : κ → Type*) (W : ∀ L, α L → T L) (U : C)
    (hR : ∀ L i, localizingClosure (ObjectProperty.ofObj (W L)) ((F L).obj (R i)))
    (hU : ∀ L, localizingClosure (ObjectProperty.ofObj (W L)) ((F L).obj U))
    (htrans : ∀ L a (n : ℤ), ∃ i, ∃ m : ℤ,
      Nonempty (HomTransfer (F L) ((W L a)⟦n⟧) ((R i)⟦m⟧)))
    (WC : ObjectProperty C) (hWC : ∀ Z, (∀ L, IsZero ((F L).obj Z)) → WC Z)
    (P : C) (d : P ⟶ U) (hP : localizingClosure (ObjectProperty.ofObj R) P)
    (hd : ∀ i (m : ℤ), Detects d ((R i)⟦m⟧))
    (Z : C) (g : U ⟶ Z) (h : Z ⟶ P⟦(1 : ℤ)⟧) (hT : Triangle.mk d g h ∈ distTriang C) :
    WC Z := by
  refine hWC Z (fun L => ?_)
  have := isIso_map_of_transfer (F L) (hF L) R (W L) d hP (hR L) (hU L) (htrans L) hd
  exact Triangle.isZero₃_of_isIso₁ _ ((F L).map_distinguished _ hT) this

end Bost.MeyerNest
