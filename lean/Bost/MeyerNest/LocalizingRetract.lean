module

public import Bost.MeyerNest.Localizing
public import Bost.Analytic.ProjectiveDirac

@[expose] public noncomputable section

open CategoryTheory Category Limits Pretriangulated Preadditive

namespace Bost.MeyerNest

universe u v

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasCountableCoproducts C]

theorem IsLocalizing.prop_retract {Q : ObjectProperty C} (hQ : IsLocalizing Q)
    {A B : C} (i : A ⟶ B) (r : B ⟶ A) (hr : i ≫ r = 𝟙 A) (hB : Q B) : Q A := by
  let X : ℕ → C := fun _ => B
  let ρ : ∀ n, X n ⟶ X (n+1) := fun _ => r ≫ i
  let d := Analytic.telescopeMap X ρ
  let e : (∐ X) ⟶ A := Sigma.desc (fun _ => r)
  have hd : ∀ n, Sigma.ι X n ≫ d = Sigma.ι X n - ρ n ≫ Sigma.ι X (n+1) := by
    intro n
    rw [show d = 𝟙 _ - Analytic.telescopeShift X ρ from rfl, comp_sub, comp_id,
      Analytic.telescopeShift, Sigma.ι_comp_desc]
  have he : d ≫ e = 0 := by
    apply Sigma.hom_ext
    intro n
    rw [← Category.assoc, hd, sub_comp, Category.assoc, comp_zero]
    change Sigma.ι X n ≫ Sigma.desc (fun _ => r) -
      (r ≫ i) ≫ Sigma.ι X (n + 1) ≫ Sigma.desc (fun _ => r) = 0
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc, Category.assoc, hr, Category.comp_id, sub_self]
  obtain ⟨P,g,w,hT⟩ := distinguished_cocone_triangle d
  obtain ⟨f,hf⟩ := (Triangle.mk d g w).yoneda_exact₂ hT e he
  have hf' : ∀ n, Sigma.ι X n ≫ g ≫ f = r := by
    intro n
    change e = g ≫ f at hf
    rw [← hf]
    exact Sigma.ι_comp_desc _ _
  have : IsIso f := Analytic.isIso_splitTelescope (Sigma.ι X) (coproductIsCoproduct X)
    ρ (fun _ => r) (fun _ => i) (fun _ => hr) (fun _ => rfl) d hd hT f hf'
  have hs : Q (∐ X) := hQ.sigma X (fun _ => hB)
  have hP : Q P := hQ.ext₃ (Triangle.mk d g w) hT hs hs
  exact hQ.prop_of_iso (asIso f) hP

end Bost.MeyerNest
