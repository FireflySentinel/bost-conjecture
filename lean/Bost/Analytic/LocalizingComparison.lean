module

public import Bost.Analytic.DiracTriangle
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.Pretriangulated CategoryTheory.ComposableArrows
open CategoryTheory.Abelian

namespace Bost.Analytic

universe u v u' v'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasCountableCoproducts C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasCountableCoproducts D]
  {F R : C ⥤ D} (η : F ⟶ R) [F.IsHomological] [R.IsHomological]

private def fiveTerms (F : C ⥤ D) (T : Triangle C) : ComposableArrows D 4 :=
  mk₄ (F.map T.mor₁) (F.map T.mor₂) (F.map T.mor₃) (F.map (-(T.mor₁⟦(1 : ℤ)⟧')))

omit [HasCountableCoproducts C] [HasCountableCoproducts D] in
private theorem fiveTerms_exact (F : C ⥤ D) [F.IsHomological] (T : Triangle C)
    (hT : T ∈ distTriang C) : (fiveTerms F T).Exact := by
  exact exact_of_δ₀ (F.map_distinguished_exact T hT).exact_toComposableArrows
    (exact_of_δ₀ (F.map_distinguished_exact T.rotate (rot_of_distTriang T hT)).exact_toComposableArrows
      (F.map_distinguished_exact T.rotate.rotate
        (rot_of_distTriang _ (rot_of_distTriang T hT))).exact_toComposableArrows)

omit [HasCountableCoproducts C] [HasCountableCoproducts D] in
private theorem isIso_compare_cone (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : IsIso (η.app T.obj₁)) (h₂ : IsIso (η.app T.obj₂))
    (h₄ : IsIso (η.app (T.obj₁⟦(1 : ℤ)⟧))) (h₅ : IsIso (η.app (T.obj₂⟦(1 : ℤ)⟧))) :
    IsIso (η.app T.obj₃) := by
  let f : fiveTerms F T ⟶ fiveTerms R T :=
    homMk₄ (η.app _) (η.app _) (η.app _) (η.app _) (η.app _)
      (η.naturality T.mor₁) (η.naturality T.mor₂) (η.naturality T.mor₃)
      (η.naturality (-(T.mor₁⟦(1 : ℤ)⟧')))
  have : Epi (app' f 0) := by change Epi (η.app T.obj₁); infer_instance
  have : Mono (app' f 4) := by change Mono (η.app (T.obj₂⟦(1 : ℤ)⟧)); infer_instance
  exact isIso_of_epi_of_isIso_of_isIso_of_mono (fiveTerms_exact F T hT) (fiveTerms_exact R T hT)
    f inferInstance h₂ h₄ inferInstance

omit [HasZeroObject C] [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasCountableCoproducts C] [Abelian D] [HasCountableCoproducts D]
    [F.IsHomological] [R.IsHomological] in
private theorem isIso_compare_iso {X Y : C} (e : X ≅ Y) (hX : IsIso (η.app X)) :
    IsIso (η.app Y) := by
  rw [show η.app Y = inv (F.map e.hom) ≫ η.app X ≫ R.map e.hom from by
    rw [← η.naturality e.hom, IsIso.inv_hom_id_assoc]]
  infer_instance

omit [HasZeroObject C] [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasCountableCoproducts C] [Abelian D] [HasCountableCoproducts D]
    [F.IsHomological] [R.IsHomological] in
private theorem isIso_compare_retract {X Y : C} (i : X ⟶ Y) (r : Y ⟶ X)
    (h : i ≫ r = 𝟙 X) (hY : IsIso (η.app Y)) : IsIso (η.app X) := by
  refine ⟨⟨R.map i ≫ inv (η.app Y) ≫ F.map r, ?_, ?_⟩⟩
  · rw [← Category.assoc, ← η.naturality, Category.assoc, IsIso.hom_inv_id_assoc,
      ← F.map_comp, h, F.map_id]
  · rw [Category.assoc, Category.assoc, η.naturality, IsIso.inv_hom_id_assoc, ← R.map_comp, h, R.map_id]

variable (hF : ∀ (J : Type) [Countable J], PreservesColimitsOfShape (Discrete J) F)
  (hR : ∀ (J : Type) [Countable J], PreservesColimitsOfShape (Discrete J) R)

include hF hR in
omit [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [Abelian D] [F.IsHomological] [R.IsHomological] in
private theorem isIso_compare_coprod {J : Type} [Countable J] (X : J → C)
    (hX : ∀ j, IsIso (η.app (X j))) : IsIso (η.app (∐ X)) := by
  let := hF J
  let := hR J
  let u : (∐ fun j => F.obj (X j)) ⟶ ∐ fun j => R.obj (X j) :=
    Sigma.desc fun j => η.app (X j) ≫ Sigma.ι (fun i => R.obj (X i)) j
  let v : (∐ fun j => R.obj (X j)) ⟶ ∐ fun j => F.obj (X j) :=
    Sigma.desc fun j => inv (η.app (X j)) ≫ Sigma.ι (fun i => F.obj (X i)) j
  have : IsIso u := by
    refine ⟨⟨v, ?_, ?_⟩⟩ <;> apply Sigma.hom_ext <;> intro j
    · have := hX j
      simp [u, v]
    · have := hX j
      simp [u, v]
  have hu : sigmaComparison F X ≫ η.app (∐ X) = u ≫ sigmaComparison R X := by
    apply Sigma.hom_ext
    intro j
    simpa only [Category.assoc, ι_comp_sigmaComparison_assoc, u, Sigma.ι_comp_desc_assoc,
      ι_comp_sigmaComparison] using η.naturality (Sigma.ι X j)
  rw [show η.app (∐ X) = inv (sigmaComparison F X) ≫ u ≫ sigmaComparison R X from by
    rw [← hu, IsIso.inv_hom_id_assoc]]
  infer_instance

include hF hR in
theorem isIso_compare_on_countableLocalizingClosure {P : ObjectProperty C}
    (h : ∀ {X : C}, P X → ∀ n : ℤ, IsIso (η.app (X⟦n⟧)))
    {X : C} (hX : CountableLocalizingClosure P X) :
    ∀ n : ℤ, IsIso (η.app (X⟦n⟧)) := by
  induction hX with
  | basic hX => exact h hX
  | iso e hX ih =>
    intro n
    exact isIso_compare_iso η ((shiftFunctor C n).mapIso e) (ih n)
  | retract i r hr hX ih =>
    intro n
    exact isIso_compare_retract η ((shiftFunctor C n).map i) ((shiftFunctor C n).map r)
      (by rw [← Functor.map_comp, hr]; exact (shiftFunctor C n).map_id _) (ih n)
  | shift m hX ih =>
    intro n
    exact isIso_compare_iso η ((shiftFunctorAdd C m n).app _) (ih (m + n))
  | cone T hT h₁ h₂ ih₁ ih₂ =>
    intro n
    exact isIso_compare_cone η (T⟦n⟧) (Triangle.shift_distinguished T hT n)
      (ih₁ n) (ih₂ n)
      (isIso_compare_iso η ((shiftFunctorAdd C n 1).app _) (ih₁ (n + 1)))
      (isIso_compare_iso η ((shiftFunctorAdd C n 1).app _) (ih₂ (n + 1)))
  | coprod U hU ih =>
    intro n
    exact isIso_compare_iso η (PreservesCoproduct.iso (shiftFunctor C n) U).symm
      (isIso_compare_coprod η hF hR (fun j => (U j)⟦n⟧) (fun j => ih j n))

include hF hR in
theorem isIso_compare_on_countableLocalizingClosure_zero {P : ObjectProperty C}
    (h : ∀ {X : C}, P X → ∀ n : ℤ, IsIso (η.app (X⟦n⟧)))
    {X : C} (hX : CountableLocalizingClosure P X) : IsIso (η.app X) :=
  isIso_compare_iso η ((shiftFunctorZero C ℤ).app X)
    (isIso_compare_on_countableLocalizingClosure η hF hR h hX 0)

end Bost.Analytic
