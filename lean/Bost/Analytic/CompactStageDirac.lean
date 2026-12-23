module

public import Bost.Analytic.ProjectiveDirac

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace Bost.Analytic

universe u v u₁ v₁ u₂ v₂

section Pairing

variable {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
  {E : Type u₂} [Category.{v₂} E]
  (indOpen : D ⥤ C) (resOpen : C ⥤ D) (adj : indOpen ⊣ resOpen)
  (indCompact : E ⥤ D) (resCompact : D ⥤ E)
  (B : E)
  (hProper : ∀ Y : D, Function.Bijective
    (resCompact.map : ((indCompact.obj B) ⟶ Y) → (resCompact.obj (indCompact.obj B) ⟶ resCompact.obj Y)))

def compactStageHomEquiv (A : C) :
    (indOpen.obj (indCompact.obj B) ⟶ A) ≃
      (resCompact.obj (indCompact.obj B) ⟶ resCompact.obj (resOpen.obj A)) :=
  (adj.homEquiv (indCompact.obj B) A).trans (Equiv.ofBijective _ (hProper (resOpen.obj A)))

theorem compactStageHomEquiv_natural {A A' : C} (f : indOpen.obj (indCompact.obj B) ⟶ A) (g : A ⟶ A') :
    compactStageHomEquiv indOpen resOpen adj indCompact resCompact B hProper A' (f ≫ g) =
      compactStageHomEquiv indOpen resOpen adj indCompact resCompact B hProper A f ≫
        (resOpen ⋙ resCompact).map g := by
  change resCompact.map (adj.homEquiv (indCompact.obj B) A' (f ≫ g)) =
    resCompact.map (adj.homEquiv (indCompact.obj B) A f) ≫ resCompact.map (resOpen.map g)
  rw [adj.homEquiv_naturality_right, Functor.map_comp]

variable (A : C) (bott : (resOpen ⋙ resCompact).obj A ≅ resCompact.obj (indCompact.obj B))

def compactStageReplacementMap : indOpen.obj (indCompact.obj B) ⟶ A :=
  (compactStageHomEquiv indOpen resOpen adj indCompact resCompact B hProper A).symm bott.inv

def compactStageReplacementSection :
    (resOpen ⋙ resCompact).obj A ⟶ (resOpen ⋙ resCompact).obj (indOpen.obj (indCompact.obj B)) :=
  bott.hom ≫ compactStageHomEquiv indOpen resOpen adj indCompact resCompact B hProper _ (𝟙 _)

theorem compactStageReplacement_splits :
    compactStageReplacementSection indOpen resOpen adj indCompact resCompact B hProper A bott ≫
      (resOpen ⋙ resCompact).map
        (compactStageReplacementMap indOpen resOpen adj indCompact resCompact B hProper A bott) = 𝟙 _ := by
  let d := compactStageReplacementMap indOpen resOpen adj indCompact resCompact B hProper A bott
  have he := compactStageHomEquiv_natural indOpen resOpen adj indCompact resCompact B hProper (𝟙 _) d
  rw [Category.id_comp] at he
  unfold compactStageReplacementSection
  rw [Category.assoc, ← he]
  change bott.hom ≫ _ = _
  rw [show compactStageHomEquiv indOpen resOpen adj indCompact resCompact B hProper A d = bott.inv from
    (compactStageHomEquiv indOpen resOpen adj indCompact resCompact B hProper A).apply_symm_apply bott.inv,
    Iso.hom_inv_id]

end Pairing

section Resolution

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCountableCoproducts C]
  {I : Type*} [Countable I] {D : I → Type u₁} [∀ i, Category.{v₁} (D i)]
  {E : I → Type u₂} [∀ i, Category.{v₂} (E i)]
  [∀ i, HasZeroObject (E i)] [∀ i, Preadditive (E i)] [∀ i, HasShift (E i) ℤ]
  [∀ (i : I) (n : ℤ), (shiftFunctor (E i) n).Additive] [∀ i, Pretriangulated (E i)]
  (indOpen : ∀ i, D i ⥤ C) (resOpen : ∀ i, C ⥤ D i)
  (indCompact : ∀ i, E i ⥤ D i) (resCompact : ∀ i, D i ⥤ E i)

local notation "res" => (fun (i : I) => resOpen i ⋙ resCompact i)

theorem exists_DiracTriangle_of_compactStagePairings
    (adj : ∀ i, indOpen i ⊣ resOpen i)
    [hAdd : ∀ (i : I), (res i).Additive] [hShift : ∀ (i : I), (res i).CommShift ℤ]
    [hExact : ∀ (i : I), (res i).IsTriangulated]
    (hSum : ∀ (i : I), PreservesColimitsOfShape (Discrete ℕ) (res i))
    (P : ObjectProperty C) (B : ∀ i, C → E i)
    (hP : ∀ i A, CountableLocalizingClosure P ((indOpen i).obj ((indCompact i).obj (B i A))))
    (hProper : ∀ i A (Y : D i), Function.Bijective ((resCompact i).map :
      ((indCompact i).obj (B i A) ⟶ Y) → ((resCompact i).obj ((indCompact i).obj (B i A)) ⟶ (resCompact i).obj Y)))
    (bott : ∀ i A, (res i).obj A ≅ (resCompact i).obj ((indCompact i).obj (B i A)))
    (A : C) :
    ∃ T : Triangle C, T.obj₂ = A ∧ T ∈ distTriang C ∧ CountableLocalizingClosure P T.obj₁ ∧
      (∀ i, IsIso ((res i).map T.mor₁)) ∧ ∀ i, IsZero ((res i).obj T.obj₃) := by
  let X (i : I) (A : C) := (indOpen i).obj ((indCompact i).obj (B i A))
  let e (i : I) (A : C) : X i A ⟶ A := compactStageReplacementMap
    (indOpen i) (resOpen i) (adj i) (indCompact i) (resCompact i) (B i A) (hProper i A) A (bott i A)
  let s (i : I) (A : C) : (res i).obj A ⟶ (res i).obj (X i A) := compactStageReplacementSection
    (indOpen i) (resOpen i) (adj i) (indCompact i) (resCompact i) (B i A) (hProper i A) A (bott i A)
  exact @exists_DiracTriangle_of_independentReplacements C _ _ _ _ _ _ _ I E _ _ _ _ _ _
    res P hAdd hShift hExact _ hSum X e hP s
    (fun i A => compactStageReplacement_splits
      (indOpen i) (resOpen i) (adj i) (indCompact i) (resCompact i) (B i A) (hProper i A) A (bott i A)) A

end Resolution

end Bost.Analytic
