module

public import Bost.MeyerNest.Functor

@[expose] public section

namespace Bost.MeyerNest

open CategoryTheory Category Limits Pretriangulated ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCountableCoproducts C]

theorem exists_dirac_triangle {ι : Type} [Countable ι] (R : ι → C)
    (hcount : ∀ i (n : ℤ) (Y : C), Countable ((R i)⟦n⟧ ⟶ Y))
    (hcomp : ∀ i (n : ℤ), IsSeqCompact ((R i)⟦n⟧))
    (CI WC : ObjectProperty C) (hRCI : ∀ i, localizingClosure CI (R i)) (U : C)
    (hWE : ∀ (P : C) (d : P ⟶ U), localizingClosure (ObjectProperty.ofObj R) P →
      (∀ i (m : ℤ), Detects d ((R i)⟦m⟧)) →
      ∀ (Z : C) (g : U ⟶ Z) (h : Z ⟶ P⟦(1 : ℤ)⟧), Triangle.mk d g h ∈ distTriang C → WC Z)
    (τ : C → C ⥤ C) [∀ A, (τ A).CommShift ℤ] [∀ A, (τ A).IsTriangulated]
    (hτ : ∀ A, PreservesCountableCoproducts (τ A))
    (hτU : ∀ A, Nonempty ((τ A).obj U ≅ A))
    (hτCI : ∀ A X, CI X → localizingClosure CI ((τ A).obj X))
    (hτWC : ∀ A X, WC X → WC ((τ A).obj X)) (A : C) :
    ∃ (P N : C) (D : P ⟶ A) (u : A ⟶ N) (w : N ⟶ P⟦(1 : ℤ)⟧),
      Triangle.mk D u w ∈ distTriang C ∧ localizingClosure CI P ∧ WC N := by
  obtain ⟨P₀, d, hP₀, hd⟩ := exists_cellular_approximation R hcount hcomp U
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle d
  have hZ : WC Z := hWE P₀ d hP₀ (fun i m => hd _ (localizingClosure_shift_ofObj R i m)) Z g h hT
  obtain ⟨e⟩ := hτU A
  have hT₀ := (τ A).map_distinguished _ hT
  refine ⟨(τ A).obj P₀, (τ A).obj Z, (τ A).map d ≫ e.hom, e.inv ≫ (τ A).map g,
    (τ A).map h ≫ ((τ A).commShiftIso (1 : ℤ)).hom.app P₀, ?_, ?_, hτWC A Z hZ⟩
  · refine isomorphic_distinguished _ hT₀ _ ?_
    refine Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_
    · simp
    · simp
    · simp
  · have hP₀CI : localizingClosure CI P₀ :=
      localizingClosure_le (isLocalizing_localizingClosure CI)
        (by rintro _ ⟨i⟩; exact hRCI i) P₀ hP₀
    exact map_localizingClosure (τ A) (hτ A) (hτCI A) hP₀CI

end Bost.MeyerNest
