module

public import Bost.Analytic.Comparison
public import Bost.Analytic.ProjectiveDirac

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

namespace Bost.Analytic

universe u v u' v'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasCountableCoproducts C]
  {J : Type*} {D : J → Type u'}
  [∀ i, Category.{v'} (D i)] [∀ i, HasZeroObject (D i)] [∀ i, Preadditive (D i)]
  [∀ i, HasShift (D i) ℤ] [∀ (i : J) (n : ℤ), (shiftFunctor (D i) n).Additive]
  (res : ∀ i, C ⥤ D i) (ind : ∀ i, D i ⥤ C) (adj : ∀ i, ind i ⊣ res i)
  [∀ i, (res i).CommShift ℤ]

include adj in
omit [∀ i, HasZeroObject (D i)] in
theorem hom_from_compactInduced_eq_zero {P N : C}
    (hP : CountableLocalizingClosure (inducedObjects ind) P) (hN : ∀ i, IsZero ((res i).obj N))
    (n : ℤ) (f : P ⟶ N⟦n⟧) : f = 0 := by
  apply zero_from_countableLocalizingClosure hP _ n f
  intro U hU m g
  obtain ⟨i, B, rfl⟩ := hU
  have hz : IsZero ((res i).obj (N⟦m⟧)) :=
    ((shiftFunctor (D i) m).map_isZero (hN i)).of_iso (((res i).commShiftIso m).app N)
  apply ((adj i).homEquiv B (N⟦m⟧)).injective
  exact hz.eq_of_tgt _ _

variable {I : Type*} [Preorder I] [DecidableEq I] [Nonempty I] [IsDirectedOrder I]
  (Y : I → C) (restrict : ∀ {i k : I}, i ≤ k → (Y k ⟶ Y i))

include adj in
omit [∀ i, HasZeroObject (D i)] in
theorem isZero_assemblySourceFunctor_of_localizing (hY : ∀ i,
    CountableLocalizingClosure (inducedObjects ind) (Y i))
    (N : C) (hN : ∀ i, IsZero ((res i).obj N)) : IsZero ((assemblySourceFunctor Y restrict).obj N) := by
  have h (x : AssemblySource Y restrict N) : x = 0 := by
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih i f =>
      have hf : f = 0 := by
        let e : N⟦(0 : ℤ)⟧ ≅ N := (shiftFunctorZero C ℤ).app N
        apply (cancel_mono e.inv).mp
        rw [zero_comp]
        exact hom_from_compactInduced_eq_zero res ind adj (hY i) hN 0 (f ≫ e.inv)
      rw [hf, map_zero]
  rw [IsZero.iff_id_eq_zero]
  apply ConcreteCategory.hom_ext
  intro x
  exact h x

include adj in
omit [∀ i, HasZeroObject (D i)] in
theorem dirac_hom_bijective {P : C} (hP : CountableLocalizingClosure (inducedObjects ind) P)
    (Q : Triangle C) (hQ : Q ∈ distTriang C) (hN : ∀ i, IsZero ((res i).obj Q.obj₃)) :
    Function.Bijective (fun f : P ⟶ Q.obj₁ => f ≫ Q.mor₁) := by
  constructor
  · intro f g hfg
    have h : (f - g) ≫ Q.mor₁ = 0 := by
      rw [Preadditive.sub_comp, sub_eq_zero]
      exact hfg
    have h' : (f - g) ≫ Q.invRotate.mor₂ = 0 := h
    obtain ⟨k, hk⟩ := Q.invRotate.coyoneda_exact₂ (inv_rot_of_distTriang Q hQ) (f - g) h'
    have hz : k = 0 := hom_from_compactInduced_eq_zero res ind adj hP hN (-1) k
    change f - g = k ≫ Q.invRotate.mor₁ at hk
    rw [hz, zero_comp] at hk
    exact sub_eq_zero.mp hk
  · intro f
    let e : Q.obj₃⟦(0 : ℤ)⟧ ≅ Q.obj₃ := (shiftFunctorZero C ℤ).app Q.obj₃
    have h : f ≫ Q.mor₂ = 0 := by
      apply (cancel_mono e.inv).mp
      rw [zero_comp]
      exact hom_from_compactInduced_eq_zero res ind adj hP hN 0 ((f ≫ Q.mor₂) ≫ e.inv)
    obtain ⟨g, hg⟩ := Q.coyoneda_exact₂ hQ f h
    exact ⟨g, hg.symm⟩

omit [Nonempty I] [IsDirectedOrder I] in
include adj in
omit [∀ i, HasZeroObject (D i)] in
theorem dirac_assemblySource_bijective (hY : ∀ i,
    CountableLocalizingClosure (inducedObjects ind) (Y i))
    (Q : Triangle C) (hQ : Q ∈ distTriang C) (hN : ∀ i, IsZero ((res i).obj Q.obj₃)) :
    Function.Bijective (sourceMap Y restrict Q.mor₁) := by
  let e (i : I) : (Y i ⟶ Q.obj₁) ≃+ (Y i ⟶ Q.obj₂) :=
    AddEquiv.ofBijective (Preadditive.rightComp (Y i) Q.mor₁)
      (dirac_hom_bijective res ind adj (hY i) Q hQ hN)
  have hcomp (i k : I) (hik : i ≤ k) :
      (e k).toAddMonoidHom.comp (sourceTransition Y restrict Q.obj₁ i k hik) =
        (sourceTransition Y restrict Q.obj₂ i k hik).comp (e i).toAddMonoidHom := by
    exact AddMonoidHom.ext fun f => Category.assoc (restrict hik) f Q.mor₁
  let E : AssemblySource Y restrict Q.obj₁ ≃+ AssemblySource Y restrict Q.obj₂ :=
    AddCommGroup.DirectLimit.congr e hcomp
  have he : E.toAddMonoidHom = sourceMap Y restrict Q.mor₁ := rfl
  rw [← he]
  exact E.bijective

end Bost.Analytic
