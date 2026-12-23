module

public import Bost.Analytic.Comparison
public import Bost.Analytic.LocalizingComparison
public import Bost.Analytic.ProjectiveDirac

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace Bost.Analytic

universe u v u' v' u'' v''

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {E : Type u''} [Category.{v''} E] [Abelian E]

private theorem isZero_of_epi_from_zero {A B : E} (f : A ⟶ B) [Epi f]
    (hA : IsZero A) : IsZero B := by
  have he : 𝟙 B = 0 := by
    rw [← cancel_epi f]
    exact hA.eq_of_src _ _
  refine ⟨fun Z => ⟨{ default := 0, uniq := fun g => ?_ }⟩,
    fun Z => ⟨{ default := 0, uniq := fun g => ?_ }⟩⟩
  · rw [← Category.id_comp g, he, zero_comp]
  · rw [← Category.comp_id g, he, comp_zero]

private theorem isIso_map_of_cone_zero (F : C ⥤ E) [F.IsHomological]
    (Q : Triangle C) (hQ : Q ∈ distTriang C) (h₀ : IsZero (F.obj Q.obj₃))
    (hNeg : IsZero (F.obj (Q.obj₃⟦(-1 : ℤ)⟧))) : IsIso (F.map Q.mor₁) := by
  have : Epi (F.map Q.mor₁) :=
    (F.map_distinguished_exact Q hQ).epi_f_iff.mpr (h₀.eq_of_tgt _ _)
  have : Mono (F.map Q.mor₁) :=
    (F.map_distinguished_exact Q.invRotate (inv_rot_of_distTriang Q hQ)).mono_g_iff.mpr
      (hNeg.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

variable [HasCountableCoproducts C] [HasCountableCoproducts E]
  {I : Type*} [Countable I] {D : I → Type u'}
  [∀ i, Category.{v'} (D i)] [∀ i, HasZeroObject (D i)] [∀ i, Preadditive (D i)]
  [∀ i, HasShift (D i) ℤ] [∀ (i : I) (n : ℤ), (shiftFunctor (D i) n).Additive]
  [∀ i, Pretriangulated (D i)]
  (res : ∀ i, C ⥤ D i) (ind : ∀ i, D i ⥤ C) (adj : ∀ i, ind i ⊣ res i)
  [∀ i, (res i).Additive] [∀ i, (res i).CommShift ℤ] [∀ i, (res i).IsTriangulated]
  (hRes : ∀ i, PreservesColimitsOfShape (Discrete ℕ) (res i))
  {T F R : C ⥤ E} [T.IsHomological] [F.IsHomological] [R.IsHomological]
  (mu : T ⟶ F) (muReduced : T ⟶ R) (compare : F ⟶ R)
  (compat : mu ≫ compare = muReduced)
  (hT : ∀ (J : Type) [Countable J], PreservesColimitsOfShape (Discrete J) T)
  (hF : ∀ (J : Type) [Countable J], PreservesColimitsOfShape (Discrete J) F)
  (hR : ∀ (J : Type) [Countable J], PreservesColimitsOfShape (Discrete J) R)
  (hCompare : ∀ i B (n : ℤ), IsIso (compare.app (((ind i).obj B)⟦n⟧)))
  (hReduced : ∀ i B (n : ℤ), IsIso (muReduced.app (((ind i).obj B)⟦n⟧)))
  (hLocalZero : ∀ N, (∀ i, IsZero ((res i).obj N)) → IsZero (T.obj N))
  (hOnto : ∀ N, Epi (mu.app N))

include adj hRes compat hT hF hR hCompare hReduced hLocalZero hOnto in
theorem assembly_isIso_of_projectiveDirac (A : C) : IsIso (mu.app A) := by
  obtain ⟨Q, hA, hQ, hP, _, hzero⟩ := exists_projectiveDiracTriangle_with_zero_cone res ind adj hRes A
  subst A
  have hzeroShift (n : ℤ) (i : I) : IsZero ((res i).obj (Q.obj₃⟦n⟧)) :=
    ((shiftFunctor (D i) n).map_isZero (hzero i)).of_iso (((res i).commShiftIso n).app Q.obj₃)
  have hSource₀ := hLocalZero Q.obj₃ hzero
  have hSourceNeg := hLocalZero (Q.obj₃⟦(-1 : ℤ)⟧) (hzeroShift (-1))
  have hTarget (N : C) (h : IsZero (T.obj N)) : IsZero (F.obj N) := by
    let := hOnto N
    exact isZero_of_epi_from_zero (mu.app N) h
  let := isIso_map_of_cone_zero T Q hQ hSource₀ hSourceNeg
  let := isIso_map_of_cone_zero F Q hQ (hTarget _ hSource₀) (hTarget _ hSourceNeg)
  have hcGen {X : C} (hX : inducedObjects ind X) (n : ℤ) : IsIso (compare.app (X⟦n⟧)) := by
    obtain ⟨i, B, rfl⟩ := hX
    exact hCompare i B n
  have hrGen {X : C} (hX : inducedObjects ind X) (n : ℤ) : IsIso (muReduced.app (X⟦n⟧)) := by
    obtain ⟨i, B, rfl⟩ := hX
    exact hReduced i B n
  let := isIso_compare_on_countableLocalizingClosure_zero compare hF hR hcGen hP
  let := isIso_compare_on_countableLocalizingClosure_zero muReduced hT hR hrGen hP
  exact assembly_isIso mu muReduced compare compat Q.mor₁

end Bost.Analytic
