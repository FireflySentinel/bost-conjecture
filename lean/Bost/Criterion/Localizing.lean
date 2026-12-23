module

public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape

@[expose] public section

namespace Bost.Criterion

open CategoryTheory Limits Pretriangulated ZeroObject

variable {C A : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category A] [Abelian A]
  {F R : C ⥤ A} (η : F ⟶ R)

def isoLocus : ObjectProperty C := fun X => ∀ n : ℤ, IsIso (η.app (X⟦n⟧))

omit [HasShift C ℤ] [Preadditive C] in
omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [Abelian A] in
theorem isIso_app_of_iso {X Y : C} (e : X ≅ Y) (h : IsIso (η.app X)) : IsIso (η.app Y) := by
  have : η.app Y = F.map e.inv ≫ η.app X ≫ R.map e.hom := by
    rw [← η.naturality, ← F.map_comp_assoc, e.inv_hom_id, F.map_id, Category.id_comp]
  rw [this]
  infer_instance

instance : (isoLocus η).IsClosedUnderIsomorphisms where
  of_iso e hX n := isIso_app_of_iso η ((shiftFunctor C n).mapIso e) (hX n)

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [Abelian A] in
theorem isoLocus_shift {X : C} (hX : isoLocus η X) (a : ℤ) : isoLocus η (X⟦a⟧) := fun b =>
  isIso_app_of_iso η ((shiftFunctorAdd C a b).app X) (hX (a + b))

omit [HasZeroObject C] [Pretriangulated C] in
theorem isoLocus_of_isZero [F.PreservesZeroMorphisms] [R.PreservesZeroMorphisms] {X : C}
    (hX : IsZero X) : isoLocus η X := fun n => by
  have h₁ : IsZero (F.obj (X⟦n⟧)) := F.map_isZero ((shiftFunctor C n).map_isZero hX)
  have h₂ : IsZero (R.obj (X⟦n⟧)) := R.map_isZero ((shiftFunctor C n).map_isZero hX)
  exact ⟨⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩⟩

theorem isIso_app_obj₃ [F.IsHomological] [R.IsHomological] (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : IsIso (η.app T.obj₁)) (h₂ : IsIso (η.app T.obj₂))
    (h₄ : IsIso (η.app (T.obj₁⟦(1 : ℤ)⟧))) (h₅ : IsIso (η.app (T.obj₂⟦(1 : ℤ)⟧))) :
    IsIso (η.app T.obj₃) := by
  have hT₂ := rot_of_distTriang T hT
  have hT₃ := rot_of_distTriang _ hT₂
  have e₁ : (ComposableArrows.mk₄ (F.map T.mor₁) (F.map T.mor₂) (F.map T.mor₃)
      (F.map (-T.mor₁⟦(1 : ℤ)⟧'))).Exact :=
    ComposableArrows.exact_of_δ₀ (F.map_distinguished_exact T hT).exact_toComposableArrows
      (ComposableArrows.exact_of_δ₀
        (F.map_distinguished_exact _ hT₂).exact_toComposableArrows
        (F.map_distinguished_exact _ hT₃).exact_toComposableArrows)
  have e₂ : (ComposableArrows.mk₄ (R.map T.mor₁) (R.map T.mor₂) (R.map T.mor₃)
      (R.map (-T.mor₁⟦(1 : ℤ)⟧'))).Exact :=
    ComposableArrows.exact_of_δ₀ (R.map_distinguished_exact T hT).exact_toComposableArrows
      (ComposableArrows.exact_of_δ₀
        (R.map_distinguished_exact _ hT₂).exact_toComposableArrows
        (R.map_distinguished_exact _ hT₃).exact_toComposableArrows)
  let φ := ComposableArrows.homMk₄ (f := ComposableArrows.mk₄ (F.map T.mor₁) (F.map T.mor₂)
      (F.map T.mor₃) (F.map (-T.mor₁⟦(1 : ℤ)⟧')))
    (g := ComposableArrows.mk₄ (R.map T.mor₁) (R.map T.mor₂) (R.map T.mor₃)
      (R.map (-T.mor₁⟦(1 : ℤ)⟧')))
    (η.app T.obj₁) (η.app T.obj₂) (η.app T.obj₃) (η.app (T.obj₁⟦(1 : ℤ)⟧))
    (η.app (T.obj₂⟦(1 : ℤ)⟧)) (η.naturality _) (η.naturality _) (η.naturality _)
    (η.naturality _)
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono e₁ e₂ φ
    (show Epi (η.app T.obj₁) by infer_instance) h₂ h₄
    (show Mono (η.app (T.obj₂⟦(1 : ℤ)⟧)) by infer_instance)

theorem isoLocus_ext₃ [F.IsHomological] [R.IsHomological] (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : isoLocus η T.obj₁) (h₂ : isoLocus η T.obj₂) :
    isoLocus η T.obj₃ := fun n =>
  isIso_app_obj₃ η _ (Triangle.shift_distinguished T hT n) (h₁ n) (h₂ n)
    (isoLocus_shift η h₁ n 1) (isoLocus_shift η h₂ n 1)

instance [F.IsHomological] [R.IsHomological] : (isoLocus η).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, isoLocus_of_isZero η (isZero_zero C)⟩
  toIsStableUnderShift := ⟨fun a => ⟨fun X hX => isoLocus_shift η hX a⟩⟩
  toIsTriangulatedClosed₂ := by
    have : (isoLocus η).IsTriangulatedClosed₃ :=
      ObjectProperty.IsTriangulatedClosed₃.mk' (fun T hT h₁ h₂ => isoLocus_ext₃ η T hT h₁ h₂)
    have : (isoLocus η).IsStableUnderShift ℤ := ⟨fun a => ⟨fun X hX => isoLocus_shift η hX a⟩⟩
    exact ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃

omit [Preadditive C] in
omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [Abelian A] in
theorem isoLocus_of_isColimit {J : Type*} [Category J] [PreservesColimitsOfShape J F]
    [PreservesColimitsOfShape J R] {D : J ⥤ C} {c : Cocone D} (hc : IsColimit c)
    (hD : ∀ j, isoLocus η (D.obj j)) : isoLocus η c.pt := fun n => by
  let S := shiftFunctor C n
  have hS : IsColimit (S.mapCocone c) := isColimitOfPreserves S hc
  have hF : IsColimit (F.mapCocone (S.mapCocone c)) := isColimitOfPreserves F hS
  have hR : IsColimit (R.mapCocone (S.mapCocone c)) := isColimitOfPreserves R hS
  let w : (D ⋙ S) ⋙ F ≅ (D ⋙ S) ⋙ R :=
    NatIso.ofComponents (fun j => @asIso _ _ _ _ (η.app ((D ⋙ S).obj j)) (hD j n))
      (fun f => η.naturality _)
  have : η.app (c.pt⟦n⟧) = (IsColimit.coconePointsIsoOfNatIso hF hR w).hom := by
    refine hF.hom_ext (fun j => ?_)
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    simp only [w, NatIso.ofComponents_hom_app, asIso_hom, Functor.mapCocone_ι_app]
    exact η.naturality _
  rw [this]
  infer_instance

instance {J : Type*} [Category J] [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J R] :
    (isoLocus η).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := fun _ ⟨h⟩ => isoLocus_of_isColimit η h.isColimit h.prop_diag_obj

theorem isIso_map_mor₁ [F.IsHomological] (T : Triangle C) (hT : T ∈ distTriang C)
    (h : ∀ n : ℤ, IsZero (F.obj (T.obj₃⟦n⟧))) : IsIso (F.map T.mor₁) := by
  have hm : Mono (F.map T.mor₁) :=
    (F.map_distinguished_exact _ (inv_rot_of_distTriang T hT)).mono_g
      ((h (-1)).eq_of_src _ _)
  have h₀ : IsZero (F.obj T.obj₃) :=
    (h 0).of_iso (F.mapIso ((shiftFunctorZero C ℤ).app T.obj₃).symm)
  have he : Epi (F.map T.mor₁) :=
    (F.map_distinguished_exact T hT).epi_f (h₀.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

theorem isIso_app_of_factor {T : Type*} [Category T] {E : Type*} [Category E]
    {Ktop F' R' : T ⥤ E} (i : F' ⟶ R') (μ₁ : Ktop ⟶ F') (μᵣ : Ktop ⟶ R') (hfac : μ₁ ≫ i = μᵣ)
    {P X : T} (D : P ⟶ X) [IsIso (Ktop.map D)] [IsIso (μᵣ.app P)] [IsIso (i.app P)]
    [IsIso (F'.map D)] : IsIso (μ₁.app X) := by
  have hP : μ₁.app P = μᵣ.app P ≫ inv (i.app P) := by
    rw [← hfac, NatTrans.comp_app, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hX : μ₁.app X = inv (Ktop.map D) ≫ μ₁.app P ≫ F'.map D := by
    rw [← μ₁.naturality, IsIso.inv_hom_id_assoc]
  rw [hX, hP]
  infer_instance

end Bost.Criterion
