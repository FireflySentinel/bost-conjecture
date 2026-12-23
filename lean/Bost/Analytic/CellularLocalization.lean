module

public import Bost.Analytic.ProjectiveDirac

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

namespace Bost.Analytic

universe u v

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCountableCoproducts C]

namespace CountableLocalizingClosure

theorem of_isZero {P : ObjectProperty C} {X : C} (hX : IsZero X) :
    CountableLocalizingClosure P X := by
  let U : Empty → C := fun a => nomatch a
  have hU : IsZero (∐ U) := by
    rw [IsZero.iff_id_eq_zero]
    apply Sigma.hom_ext
    intro a
    exact nomatch a
  exact .iso (hU.iso hX) (.coprod U fun a => nomatch a)

end CountableLocalizingClosure

theorem countableLocalizingClosure_of_cellularFiltration {P : ObjectProperty C}
    (X : ℕ → C) (Q : ℕ → Type*) [∀ n, Countable (Q n)]
    (cell : ∀ n, Q n → C) (h₀ : IsZero (X 0))
    (hCell : ∀ n q, P (cell n q))
    (hStep : ∀ n, ∃ T : Triangle C, T ∈ distTriang C ∧
      Nonempty (T.obj₁ ≅ ∐ cell n) ∧ Nonempty (T.obj₂ ≅ X (n + 1)) ∧ Nonempty (T.obj₃ ≅ X n))
    (m : ℕ) : CountableLocalizingClosure P (X m) := by
  induction m with
  | zero => exact .of_isZero h₀
  | succ n hn =>
    obtain ⟨T,hT,⟨e₁⟩,⟨e₂⟩,⟨e₃⟩⟩ := hStep n
    have hOpen : CountableLocalizingClosure P T.obj₁ :=
      .iso e₁.symm (.coprod_countable (cell n) fun q => .basic (hCell n q))
    have hOld : CountableLocalizingClosure P T.obj₃ := .iso e₃.symm hn
    have hNew : CountableLocalizingClosure P T.invRotate.obj₃ :=
      .cone T.invRotate (inv_rot_of_distTriang T hT) (.shift (-1 : ℤ) hOld) hOpen
    exact .iso e₂ hNew

end Bost.Analytic
