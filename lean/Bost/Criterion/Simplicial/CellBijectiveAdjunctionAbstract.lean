module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Tactic.CategoryTheory.Reassoc

@[expose] public section

open CategoryTheory

namespace Bost.Simplicial

universe u v

theorem square_assemble {C : Type u} [Category.{v} C] {X X₁ X₂ X₃ W J J' W' Y₁ Y₂ Y₃ : C}
    (sw : X ⟶ X₃) (a : X ⟶ X₁) (c₁ : X₁ ⟶ X₂) (d₁ : X₂ ⟶ X₃) (w : X₃ ⟶ W) (j : W ⟶ J)
    (φ : J ⟶ J') (β : W ⟶ W') (j' : W' ⟶ J') (g : X₃ ⟶ Y₃) (ω : Y₃ ⟶ W') (p : X₂ ⟶ Y₂)
    (d₂ : Y₂ ⟶ Y₃) (q : X₁ ⟶ Y₁) (c₂ : Y₁ ⟶ Y₂) (m : X ⟶ Y₁) (K : Y₁ ⟶ W')
    (hsw : sw = a ≫ c₁ ≫ d₁) (hnb : j ≫ φ = β ≫ j') (hword : w ≫ β = g ≫ ω)
    (hinat : p ≫ d₂ = d₁ ≫ g) (hcnat : q ≫ c₂ = c₁ ≫ p) (hcube : K = c₂ ≫ d₂ ≫ ω)
    (hm : m = a ≫ q) : (sw ≫ w ≫ j) ≫ φ = m ≫ K ≫ j' := by
  subst hsw hcube hm
  simp only [Category.assoc]
  rw [hnb, reassoc_of% hword, reassoc_of% hcnat, reassoc_of% hinat]

end Bost.Simplicial
