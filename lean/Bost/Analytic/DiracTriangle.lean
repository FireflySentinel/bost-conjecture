module

public import Bost.Analytic.DiracTelescope
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Triangulated.Functor

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.Pretriangulated

namespace Bost.Analytic

universe u v u' v'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasCountableCoproducts C]

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
theorem CompactForSequences.of_iso {X Y : C} (e : X ≅ Y) (hX : CompactForSequences X) :
    CompactForSequences Y := by
  intro S f
  obtain ⟨s, g, hg⟩ := hX S (e.hom ≫ f)
  refine ⟨s, fun i => e.inv ≫ g i, ?_⟩
  calc
    f = e.inv ≫ (e.hom ≫ f) := by simp
    _ = ∑ i ∈ s, (e.inv ≫ g i) ≫ Sigma.ι S i := by rw [hg, comp_sum]; simp only [Category.assoc]

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasCountableCoproducts C] in
private theorem cancel_shift {S X Y : C} (d : X ⟶ Y)
    (hd : Function.Injective (fun g : S⟦(-1 : ℤ)⟧ ⟶ X => g ≫ d))
    {g : S ⟶ X⟦(1 : ℤ)⟧} (hg : g ≫ d⟦(1 : ℤ)⟧' = 0) : g = 0 := by
  let adj := (shiftEquiv C (1 : ℤ)).symm.toAdjunction
  let e : ((S⟦(-1 : ℤ)⟧) ⟶ X) ≃ (S ⟶ X⟦(1 : ℤ)⟧) := adj.homEquiv S X
  let e' : ((S⟦(-1 : ℤ)⟧) ⟶ Y) ≃ (S ⟶ Y⟦(1 : ℤ)⟧) := adj.homEquiv S Y
  have h : e'.symm (g ≫ d⟦(1 : ℤ)⟧') = e.symm g ≫ d :=
    adj.homEquiv_naturality_right_symm g d
  have hz : e.symm (0 : S ⟶ X⟦(1 : ℤ)⟧) = 0 := by
    change (adj.homEquiv S X).symm 0 = 0
    simp [Adjunction.homEquiv_counit]
  have hz' : e'.symm (0 : S ⟶ Y⟦(1 : ℤ)⟧) = 0 := by
    change (adj.homEquiv S Y).symm 0 = 0
    simp [Adjunction.homEquiv_counit]
  apply e.symm.injective
  apply hd
  change e.symm g ≫ d = e.symm 0 ≫ d
  rw [← h, hg, hz, hz', zero_comp]

omit [HasCountableCoproducts C] in
private theorem test_zero_of_triangle (T : Triangle C) (hT : T ∈ distTriang C) (S : C)
    (h₀ : Function.Surjective (fun f : S ⟶ T.obj₁ => f ≫ T.mor₁))
    (h₁ : Function.Injective (fun f : S⟦(-1 : ℤ)⟧ ⟶ T.obj₁ => f ≫ T.mor₁))
    (f : S ⟶ T.obj₃) : f = 0 := by
  have hfd : f ≫ T.mor₃ = 0 := cancel_shift T.mor₁ h₁ (by
    rw [Category.assoc, comp_distTriang_mor_zero₃₁ _ hT, comp_zero])
  obtain ⟨g, rfl⟩ := T.coyoneda_exact₃ hT f hfd
  obtain ⟨v, rfl⟩ := h₀ g
  rw [Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]

variable {J : Type*} [Countable J] (S : J → C)
  [∀ (i : J) (X : C), Countable (S i ⟶ X)]

theorem exists_testDiracTriangle
    (hS : ∀ i, CompactForSequences (S i))
    (hShift : ∀ i, ∃ j, Nonempty (S j ≅ (S i)⟦(-1 : ℤ)⟧)) (A : C) :
    ∃ T : Triangle C, T.obj₂ = A ∧ T ∈ distTriang C ∧
      CountableLocalizingClosure (testObjects S) T.obj₁ ∧
      ∀ (i : J) (f : S i ⟶ T.obj₃), f = 0 := by
  have hS' (i : J) : CompactForSequences ((S i)⟦(-1 : ℤ)⟧) := by
    obtain ⟨j, ⟨e⟩⟩ := hShift i
    exact (hS j).of_iso e
  obtain ⟨P, d, hP, hd⟩ := exists_compactApproximation S A hS hS'
  obtain ⟨N, b, c, hT⟩ := distinguished_cocone_triangle d
  let T := Triangle.mk d b c
  refine ⟨T, rfl, hT, hP, fun i f => test_zero_of_triangle T hT (S i) (hd i).2 ?_ f⟩
  obtain ⟨j, ⟨e⟩⟩ := hShift i
  intro g k hgk
  apply (cancel_epi e.hom).1
  apply (hd j).1
  change g ≫ d = k ≫ d at hgk
  change (e.hom ≫ g) ≫ d = (e.hom ≫ k) ≫ d
  simpa only [Category.assoc] using congrArg (fun a => e.hom ≫ a) hgk

section Orthogonal

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasCountableCoproducts C] in
private theorem shifted_hom_zero {X Y : C}
    (h : ∀ n : ℤ, ∀ f : X ⟶ Y⟦n⟧, f = 0) (m n : ℤ) (f : X⟦m⟧ ⟶ Y⟦n⟧) : f = 0 := by
  let adj := (shiftEquiv C m).toAdjunction
  let e : (X⟦m⟧ ⟶ Y⟦n⟧) ≃ (X ⟶ (Y⟦n⟧)⟦-m⟧) := adj.homEquiv X (Y⟦n⟧)
  let δ : Y⟦n + -m⟧ ≅ (Y⟦n⟧)⟦-m⟧ := (shiftFunctorAdd C n (-m)).app Y
  have hh : e f = 0 := by
    apply (cancel_mono δ.inv).1
    rw [zero_comp]
    exact h _ _
  apply e.injective
  rw [hh]
  change 0 = (adj.homEquiv X (Y⟦n⟧)) 0
  simp [Adjunction.homEquiv_unit]

theorem zero_from_countableLocalizingClosure {P : ObjectProperty C} {X Y : C}
    (hX : CountableLocalizingClosure P X)
    (h : ∀ {U : C}, P U → ∀ n : ℤ, ∀ f : U ⟶ Y⟦n⟧, f = 0) :
    ∀ n : ℤ, ∀ f : X ⟶ Y⟦n⟧, f = 0 := by
  induction hX with
  | basic hU => exact h hU
  | iso e hU ih =>
    intro n f
    apply (cancel_epi e.hom).1
    simpa only [comp_zero] using ih n (e.hom ≫ f)
  | retract i r hr hU ih =>
    intro n f
    have hh := congrArg (fun z => i ≫ z) (ih n (r ≫ f))
    simpa only [← Category.assoc, hr, Category.id_comp, comp_zero] using hh
  | shift m hU ih =>
    exact shifted_hom_zero ih m
  | cone T hT h₁ h₂ ih₁ ih₂ =>
    intro n f
    obtain ⟨g, rfl⟩ := T.yoneda_exact₃ hT f (ih₂ n (T.mor₂ ≫ f))
    rw [shifted_hom_zero ih₁ 1 n g, comp_zero]
  | coprod U hU ih =>
    intro n f
    apply Sigma.hom_ext
    intro j
    simpa only [comp_zero] using ih j n (Sigma.ι U j ≫ f)

theorem isZero_of_localizing_tests {P : ObjectProperty C} {X : C}
    (hX : CountableLocalizingClosure P X)
    (h : ∀ {U : C}, P U → ∀ n : ℤ, ∀ f : U ⟶ X⟦n⟧, f = 0) :
    IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  let e : X⟦(0 : ℤ)⟧ ≅ X := (shiftFunctorZero C ℤ).app X
  apply (cancel_mono e.inv).1
  rw [zero_comp]
  exact zero_from_countableLocalizingClosure hX h 0 (𝟙 X ≫ e.inv)

end Orthogonal

section Restrict

variable {D : Type u'} [Category.{v'} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasCountableCoproducts D]
  (R : C ⥤ D) [R.CommShift ℤ] [R.IsTriangulated]
  (hR : ∀ (K : Type) [Countable K], PreservesColimitsOfShape (Discrete K) R)

include hR in
theorem map_countableLocalizingClosure {P : ObjectProperty C} {Q : ObjectProperty D}
    (h : ∀ {X : C}, P X → CountableLocalizingClosure Q (R.obj X))
    {X : C} (hX : CountableLocalizingClosure P X) : CountableLocalizingClosure Q (R.obj X) := by
  induction hX with
  | basic hX => exact h hX
  | iso e hX ih => exact .iso (R.mapIso e) ih
  | retract i r hr hX ih => exact .retract (R.map i) (R.map r) (by rw [← R.map_comp, hr, R.map_id]) ih
  | shift n hX ih => exact .iso ((R.commShiftIso n).symm.app _) (.shift n ih)
  | cone T hT h₁ h₂ ih₁ ih₂ => exact .cone (R.mapTriangle.obj T) (R.map_distinguished T hT) ih₁ ih₂
  | @coprod K _ U hU ih =>
    let := hR K
    exact .iso (PreservesCoproduct.iso R U).symm (.coprod _ ih)

include hR in
theorem restriction_isIso_of_tests {P : ObjectProperty C} {Q : ObjectProperty D}
    (T : Triangle C) (hT : T ∈ distTriang C) (hP : CountableLocalizingClosure P T.obj₁)
    (hA : CountableLocalizingClosure Q (R.obj T.obj₂))
    (hInd : ∀ {X : C}, P X → CountableLocalizingClosure Q (R.obj X))
    (hOrth : ∀ {U : D}, Q U → ∀ n : ℤ, ∀ f : U ⟶ (R.obj T.obj₃)⟦n⟧, f = 0) :
    IsIso (R.map T.mor₁) := by
  let U := R.mapTriangle.obj T
  have hU : U ∈ distTriang D := R.map_distinguished T hT
  have hN : CountableLocalizingClosure Q U.obj₃ :=
    .cone U hU (map_countableLocalizingClosure R hR hInd hP) hA
  exact (U.isZero₃_iff_isIso₁ hU).mp (isZero_of_localizing_tests hN hOrth)

end Restrict

section Family

variable {I : Type*} {D : I → Type u'}
  [∀ i, Category.{v'} (D i)] [∀ i, HasZeroObject (D i)] [∀ i, Preadditive (D i)]
  [∀ i, HasShift (D i) ℤ] [∀ (i : I) (n : ℤ), (shiftFunctor (D i) n).Additive]
  [∀ i, Pretriangulated (D i)] [∀ i, HasCountableCoproducts (D i)]
  (R : ∀ i, C ⥤ D i) [∀ i, (R i).CommShift ℤ] [∀ i, (R i).IsTriangulated]
  (hR : ∀ (i : I) (K : Type) [Countable K], PreservesColimitsOfShape (Discrete K) (R i))
  (Q : ∀ i, ObjectProperty (D i))

include hR in
theorem exists_restrictionDiracTriangle (A : C)
    (hS : ∀ j, CompactForSequences (S j))
    (hShift : ∀ j, ∃ k, Nonempty (S k ≅ (S j)⟦(-1 : ℤ)⟧))
    (hA : ∀ i, CountableLocalizingClosure (Q i) ((R i).obj A))
    (hInd : ∀ i j, CountableLocalizingClosure (Q i) ((R i).obj (S j)))
    (hLift : ∀ (i : I) {U : D i}, Q i U → ∀ n : ℤ, ∃ j : J, ∀ X : C,
      Nonempty ((S j ⟶ X) ≃ (U ⟶ ((R i).obj X)⟦n⟧))) :
    ∃ T : Triangle C, T.obj₂ = A ∧ T ∈ distTriang C ∧
      CountableLocalizingClosure (testObjects S) T.obj₁ ∧
      ∀ i, IsIso ((R i).map T.mor₁) := by
  obtain ⟨T, hEq, hT, hP, hN⟩ := exists_testDiracTriangle S hS hShift A
  refine ⟨T, hEq, hT, hP, fun i => restriction_isIso_of_tests (Q := Q i) (R i) (hR i) T hT hP ?_ ?_ ?_⟩
  · rw [hEq]
    exact hA i
  · rintro X ⟨j, rfl⟩
    exact hInd i j
  · intro U hU n g
    obtain ⟨j, hj⟩ := hLift i hU n
    obtain ⟨e⟩ := hj T.obj₃
    apply e.symm.injective
    rw [hN j (e.symm g), hN j (e.symm 0)]

end Family

end Bost.Analytic
