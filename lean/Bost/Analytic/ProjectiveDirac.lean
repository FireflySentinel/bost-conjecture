module

public import Bost.Analytic.DiracTriangle
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.List

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.Pretriangulated
open scoped BigOperators

namespace Bost.Analytic

universe u v u' v'

section SplitTelescope

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {A B P : D} {X : ℕ → D}

variable (j : ∀ n, X n ⟶ B) (hB : IsColimit (Cofan.mk B j))
  (r : ∀ n, X n ⟶ X (n + 1)) (p : ∀ n, X n ⟶ A) (σ : ∀ n, A ⟶ X n)
  (hσ : ∀ n, σ n ≫ p n = 𝟙 A) (hr : ∀ n, r n = p n ≫ σ (n + 1))
  (d : B ⟶ B) (hd : ∀ n, j n ≫ d = j n - r n ≫ j (n + 1))

include hB hσ hr hd in
theorem isIso_splitTelescope {v : B ⟶ P} {w : P ⟶ B⟦(1 : ℤ)⟧}
    (hT : Triangle.mk d v w ∈ distTriang D) (f : P ⟶ A)
    (hf : ∀ n, j n ≫ v ≫ f = p n) : IsIso f := by
  let js : ℕ → (A ⟶ B) := fun n => σ n ≫ j n
  let t : ∀ n, X n ⟶ B :=
    fun n => j n - p n ≫ ∑ k ∈ Finset.range (n + 1), js k
  let b : B ⟶ B := hB.desc (Cofan.mk B t)
  have hb (n : ℕ) : j n ≫ b = t n := hB.fac (Cofan.mk B t) ⟨n⟩
  have hσt (n : ℕ) : σ (n + 1) ≫ t (n + 1) = -(∑ k ∈ Finset.range (n + 1), js k) := by
    change σ (n + 1) ≫ (j (n + 1) - p (n + 1) ≫ ∑ k ∈ Finset.range (n + 1 + 1), js k) = _
    rw [comp_sub, ← Category.assoc, hσ, Category.id_comp, Finset.sum_range_succ, sub_add_eq_sub_sub]
    change js (n + 1) - (∑ k ∈ Finset.range (n + 1), js k) - js (n + 1) = _
    abel
  have hdb : d ≫ b = 𝟙 B := by
    apply hB.hom_ext
    intro n
    rcases n with ⟨n⟩
    change j n ≫ d ≫ b = j n ≫ 𝟙 B
    rw [← Category.assoc, hd, sub_comp, Category.assoc, hb, hb, hr, Category.assoc, hσt,
      comp_neg, sub_neg_eq_add, Category.comp_id]
    exact sub_add_cancel _ _
  have : Mono d := ⟨fun g g' h => by
    simpa only [Category.assoc, hdb, Category.comp_id] using congrArg (fun k => k ≫ b) h⟩
  have hw : w = 0 := by
    exact (Triangle.mk d v w).mor₃_eq_zero_of_mono₁ hT (inferInstance : Mono d)
  have hv : Epi v := by
    constructor
    intro Y a b' hab
    have hdiff : v ≫ (a - b') = 0 := by rw [comp_sub, hab, sub_self]
    obtain ⟨g, hg⟩ := (Triangle.mk d v w).yoneda_exact₃ hT (a - b') hdiff
    apply sub_eq_zero.mp
    change a - b' = w ≫ g at hg
    simpa [hw] using hg
  have hstep (n : ℕ) : j n ≫ v = r n ≫ j (n + 1) ≫ v := by
    have hz := comp_distTriang_mor_zero₁₂ (Triangle.mk d v w) hT
    change d ≫ v = 0 at hz
    have hh : (j n ≫ d) ≫ v = 0 := by rw [Category.assoc, hz, comp_zero]
    rw [hd, sub_comp, Category.assoc, sub_eq_zero] at hh
    exact hh
  have hjsStep (n : ℕ) : js n ≫ v = js (n + 1) ≫ v := by
    change (σ n ≫ j n) ≫ v = (σ (n + 1) ≫ j (n + 1)) ≫ v
    rw [Category.assoc, hstep n, hr, ← Category.assoc (σ n), ← Category.assoc (σ n), hσ,
      Category.id_comp, Category.assoc]
  have hjs (n : ℕ) : js n ≫ v = js 0 ≫ v := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hjsStep n).symm.trans ih
  let g : A ⟶ P := js 0 ≫ v
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply (cancel_epi v).1
    apply hB.hom_ext
    intro n
    rcases n with ⟨n⟩
    change j n ≫ v ≫ f ≫ g = j n ≫ v ≫ 𝟙 P
    calc
      j n ≫ v ≫ f ≫ g = (j n ≫ v ≫ f) ≫ g := by simp only [Category.assoc]
      _ = p n ≫ (js 0 ≫ v) := by rw [hf]
      _ = p n ≫ (js (n + 1) ≫ v) := congrArg (fun a => p n ≫ a) (hjs (n + 1)).symm
      _ = j n ≫ v ≫ 𝟙 P := by
        rw [Category.comp_id, hstep n, hr]
        simp only [js, Category.assoc]
  · change ((σ 0 ≫ j 0) ≫ v) ≫ f = 𝟙 A
    simp only [Category.assoc, hf, hσ]

end SplitTelescope

section Resolution

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasCountableCoproducts C]
  {I : Type*} {D : I → Type u'}
  [∀ i, Category.{v'} (D i)] [∀ i, HasZeroObject (D i)] [∀ i, Preadditive (D i)]
  [∀ i, HasShift (D i) ℤ] [∀ (i : I) (n : ℤ), (shiftFunctor (D i) n).Additive]
  [∀ i, Pretriangulated (D i)]
  (R : ∀ i, C ⥤ D i)

structure RelativeProjectiveReplacement (P : ObjectProperty C) (A : C) where
  obj : C
  toTarget : obj ⟶ A
  generated : CountableLocalizingClosure P obj
  sec : ∀ i, (R i).obj A ⟶ (R i).obj obj
  split : ∀ i, sec i ≫ (R i).map toTarget = 𝟙 ((R i).obj A)

variable {P₀ : ObjectProperty C} (replace : ∀ A : C, RelativeProjectiveReplacement R P₀ A)

private structure RelativeStep {A : C} (P : RelativeProjectiveReplacement R P₀ A) where
  next : RelativeProjectiveReplacement R P₀ A
  incl : P.obj ⟶ next.obj
  comm : incl ≫ next.toTarget = P.toTarget
  reduces : ∀ i, (R i).map incl = (R i).map P.toTarget ≫ next.sec i

variable [∀ i, (R i).Additive] [∀ i, (R i).CommShift ℤ] [∀ i, (R i).IsTriangulated]

include replace in
omit [∀ i, (R i).Additive] in
private theorem exists_relativeStep {A : C} (P : RelativeProjectiveReplacement R P₀ A) :
    Nonempty (RelativeStep R P) := by
  obtain ⟨K, u, w, hK⟩ := distinguished_cocone_triangle₁ P.toTarget
  let E := replace K
  let q := E.toTarget ≫ u
  have hq : q ≫ P.toTarget = 0 := by
    have hu := comp_distTriang_mor_zero₁₂ _ hK
    change u ≫ P.toTarget = 0 at hu
    change (E.toTarget ≫ u) ≫ P.toTarget = 0
    rw [Category.assoc, hu, comp_zero]
  obtain ⟨B, v, c, hB⟩ := distinguished_cocone_triangle q
  obtain ⟨d, hd⟩ := (Triangle.mk q v c).yoneda_exact₂ hB P.toTarget hq
  change P.toTarget = v ≫ d at hd
  have hB' : CountableLocalizingClosure P₀ B :=
    .cone (Triangle.mk q v c) hB E.generated P.generated
  let N : RelativeProjectiveReplacement R P₀ A :=
    ⟨B, d, hB', fun i => P.sec i ≫ (R i).map v, fun i => by
      rw [Category.assoc, ← Functor.map_comp, ← hd]
      exact P.split i⟩
  refine ⟨⟨N, v, hd.symm, fun i => ?_⟩⟩
  let F := R i
  let T := F.mapTriangle.obj (Triangle.mk u P.toTarget w)
  have hT : T ∈ distTriang (D i) := F.map_distinguished _ hK
  have he : (𝟙 (F.obj P.obj) - F.map P.toTarget ≫ P.sec i) ≫ T.mor₂ = 0 := by
    change (𝟙 (F.obj P.obj) - F.map P.toTarget ≫ P.sec i) ≫ F.map P.toTarget = 0
    rw [sub_comp, Category.id_comp, Category.assoc, P.split i, Category.comp_id, sub_self]
  obtain ⟨k, hk⟩ := T.coyoneda_exact₂ hT _ he
  have htime := comp_distTriang_mor_zero₁₂ _ hB
  change q ≫ v = 0 at htime
  have hkill : F.map u ≫ F.map v = 0 := by
    have hm := congrArg (fun a => E.sec i ≫ F.map a) htime
    change E.sec i ≫ F.map ((E.toTarget ≫ u) ≫ v) = E.sec i ≫ F.map 0 at hm
    simp only [Functor.map_comp, Category.assoc, Functor.map_zero, comp_zero] at hm
    rw [← Category.assoc, E.split i, Category.id_comp] at hm
    exact hm
  have hcancel := congrArg (fun a => a ≫ F.map v) hk
  change (𝟙 _ - F.map P.toTarget ≫ P.sec i) ≫ F.map v =
    (k ≫ F.map u) ≫ F.map v at hcancel
  rw [Category.assoc k, hkill, comp_zero, sub_comp, Category.id_comp, sub_eq_zero,
    Category.assoc] at hcancel
  exact hcancel

private def relativeStep {A : C} (P : RelativeProjectiveReplacement R P₀ A) : RelativeStep R P :=
  Classical.choice (exists_relativeStep R replace P)

private def relativeStage (A : C) : ℕ → RelativeProjectiveReplacement R P₀ A
  | 0 => replace A
  | n + 1 => (relativeStep R replace (relativeStage A n)).next

private def relativeInclusion (A : C) (n : ℕ) :
    (relativeStage R replace A n).obj ⟶ (relativeStage R replace A (n + 1)).obj :=
  (relativeStep R replace (relativeStage R replace A n)).incl

omit [∀ i, (R i).Additive] in
private theorem relativeStage_comm (A : C) (n : ℕ) :
    relativeInclusion R replace A n ≫ (relativeStage R replace A (n + 1)).toTarget =
      (relativeStage R replace A n).toTarget :=
  (relativeStep R replace (relativeStage R replace A n)).comm

omit [∀ i, (R i).Additive] in
private theorem relativeStage_reduces (A : C) (n : ℕ) (i : I) :
    (R i).map (relativeInclusion R replace A n) =
      (R i).map (relativeStage R replace A n).toTarget ≫ (relativeStage R replace A (n + 1)).sec i :=
  (relativeStep R replace (relativeStage R replace A n)).reduces i

variable (hR : ∀ i, PreservesColimitsOfShape (Discrete ℕ) (R i)) in
include hR replace in
theorem exists_DiracTriangle_of_relativeReplacements (A : C) :
    ∃ T : Triangle C, T.obj₂ = A ∧ T ∈ distTriang C ∧
      CountableLocalizingClosure P₀ T.obj₁ ∧
      ∀ i, IsIso ((R i).map T.mor₁) := by
  let X := fun n => (relativeStage R replace A n).obj
  let r := relativeInclusion R replace A
  let e : (∐ X) ⟶ A := Sigma.desc fun n => (relativeStage R replace A n).toTarget
  have he : telescopeMap X r ≫ e = 0 := by
    apply Sigma.hom_ext
    intro n
    simp only [telescopeMap, sub_comp, comp_sub, Category.id_comp, Category.assoc,
      telescopeShift, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, comp_zero, sub_eq_zero, e]
    exact (relativeStage_comm R replace A n).symm
  obtain ⟨P, v, c, hT⟩ := distinguished_cocone_triangle (telescopeMap X r)
  obtain ⟨f, hf⟩ := (Triangle.mk (telescopeMap X r) v c).yoneda_exact₂ hT e he
  change e = v ≫ f at hf
  have hSums : CountableLocalizingClosure P₀ (∐ X) :=
    .coprod X (fun n => (relativeStage R replace A n).generated)
  have hP : CountableLocalizingClosure P₀ P :=
    .cone (Triangle.mk (telescopeMap X r) v c) hT hSums hSums
  have hres (i : I) : IsIso ((R i).map f) := by
    let F := R i
    let := hR i
    let Y := fun n => F.obj (X n)
    let j := fun n => F.map (Sigma.ι X n)
    let p := fun n => F.map (relativeStage R replace A n).toTarget
    let σ := fun n => (relativeStage R replace A n).sec i
    let ρ := fun n => F.map (r n)
    let d := F.map (telescopeMap X r)
    let U := F.mapTriangle.obj (Triangle.mk (telescopeMap X r) v c)
    have hU : U ∈ distTriang (D i) := F.map_distinguished _ hT
    have hJ : IsColimit (Cofan.mk (F.obj (∐ X)) j) :=
      (Cofan.isColimitMapCoconeEquiv F X _).toFun (isColimitOfPreserves F (coproductIsCoproduct X))
    have hσ (n : ℕ) : σ n ≫ p n = 𝟙 (F.obj A) := (relativeStage R replace A n).split i
    have hr (n : ℕ) : ρ n = p n ≫ σ (n + 1) := relativeStage_reduces R replace A n i
    have hd (n : ℕ) : j n ≫ d = j n - ρ n ≫ j (n + 1) := by
      change F.map (Sigma.ι X n) ≫ F.map (telescopeMap X r) =
        F.map (Sigma.ι X n) - F.map (r n) ≫ F.map (Sigma.ι X (n + 1))
      rw [← F.map_comp, ← F.map_comp, ← F.map_sub, telescopeMap, comp_sub, Category.comp_id,
        telescopeShift, Sigma.ι_comp_desc]
    have hk (n : ℕ) : j n ≫ F.map v ≫ F.map f = p n := by
      change F.map (Sigma.ι X n) ≫ F.map v ≫ F.map f =
        F.map (relativeStage R replace A n).toTarget
      rw [← F.map_comp, ← hf, ← F.map_comp, Sigma.ι_comp_desc]
    exact isIso_splitTelescope j hJ ρ p σ hσ hr d hd
      (v := F.map v) (w := U.mor₃) hU (F.map f) hk
  obtain ⟨N, b, w, hfT⟩ := distinguished_cocone_triangle f
  exact ⟨Triangle.mk f b w, rfl, hfT, hP, hres⟩

section IndependentStages

variable [Countable I] (hR : ∀ i, PreservesColimitsOfShape (Discrete ℕ) (R i))
  (X : I → C → C) (e : ∀ (i : I) (A : C), X i A ⟶ A)
  (hX : ∀ i A, CountableLocalizingClosure P₀ (X i A))
  (s : ∀ (i : I) (A : C), (R i).obj A ⟶ (R i).obj (X i A))
  (hs : ∀ i A, s i A ≫ (R i).map (e i A) = 𝟙 ((R i).obj A))

private def independentReplacement (A : C) : RelativeProjectiveReplacement R P₀ A where
  obj := ∐ (fun i => X i A)
  toTarget := Sigma.desc (fun i => e i A)
  generated := .coprod_countable _ (fun i => hX i A)
  sec i := s i A ≫ (R i).map (Sigma.ι (fun j => X j A) i)
  split i := by rw [Category.assoc, ← Functor.map_comp, Sigma.ι_comp_desc, hs]

include hR hX hs in
theorem exists_DiracTriangle_of_independentReplacements (A : C) :
    ∃ T : Triangle C, T.obj₂ = A ∧ T ∈ distTriang C ∧
      CountableLocalizingClosure P₀ T.obj₁ ∧
      (∀ i, IsIso ((R i).map T.mor₁)) ∧ ∀ i, IsZero ((R i).obj T.obj₃) := by
  obtain ⟨T, hA, hT, hP, hIso⟩ :=
    exists_DiracTriangle_of_relativeReplacements R (independentReplacement R X e hX s hs) hR A
  exact ⟨T, hA, hT, hP, hIso, fun i =>
    ((R i).mapTriangle.obj T).isZero₃_of_isIso₁ ((R i).map_distinguished T hT) (hIso i)⟩

end IndependentStages

section Adjoints

variable [Countable I] (L : ∀ i, D i ⥤ C) (adj : ∀ i, L i ⊣ R i)
  (hR : ∀ i, PreservesColimitsOfShape (Discrete ℕ) (R i))

def inducedObjects : ObjectProperty C := fun X => ∃ (i : I) (B : D i), X = (L i).obj B

private def projectiveStage (A : C) : RelativeProjectiveReplacement R (inducedObjects L) A where
  obj := ∐ (fun i => (L i).obj ((R i).obj A))
  toTarget := Sigma.desc fun i => (adj i).counit.app A
  generated := .coprod_countable _ (fun i => .basic ⟨i, (R i).obj A, rfl⟩)
  sec i := (adj i).unit.app ((R i).obj A) ≫ (R i).map (Sigma.ι (fun j => (L j).obj ((R j).obj A)) i)
  split i := by
    rw [Category.assoc, ← Functor.map_comp, Sigma.ι_comp_desc]
    exact (adj i).right_triangle_components A

include hR adj in
theorem exists_projectiveDiracTriangle (A : C) :
    ∃ T : Triangle C, T.obj₂ = A ∧ T ∈ distTriang C ∧
      CountableLocalizingClosure (inducedObjects L) T.obj₁ ∧
      ∀ i, IsIso ((R i).map T.mor₁) :=
  exists_DiracTriangle_of_relativeReplacements R (projectiveStage R L adj) hR A

include hR adj in
theorem exists_projectiveDiracTriangle_with_zero_cone (A : C) :
    ∃ T : Triangle C, T.obj₂ = A ∧ T ∈ distTriang C ∧
      CountableLocalizingClosure (inducedObjects L) T.obj₁ ∧
      (∀ i, IsIso ((R i).map T.mor₁)) ∧ ∀ i, IsZero ((R i).obj T.obj₃) := by
  obtain ⟨T, hA, hT, hP, hIso⟩ := exists_projectiveDiracTriangle R L adj hR A
  refine ⟨T, hA, hT, hP, hIso, fun i => ?_⟩
  exact ((R i).mapTriangle.obj T).isZero₃_of_isIso₁ ((R i).map_distinguished T hT) (hIso i)

end Adjoints

end Resolution

abbrev FiniteSubgroup (G : Type*) [Group G] :=
  {H : Subgroup G // (H : Set G).Finite}

instance finiteSubgroup_countable {G : Type*} [Group G] [Countable G] :
    Countable (FiniteSubgroup G) := by
  classical
  refine Function.Injective.countable (f := fun H : FiniteSubgroup G => H.property.toFinset) ?_
  intro H K e
  change H.property.toFinset = K.property.toFinset at e
  apply Subtype.ext
  apply Subgroup.ext
  intro g
  change g ∈ (H.val : Set G) ↔ g ∈ (K.val : Set G)
  rw [← H.property.mem_toFinset, ← K.property.mem_toFinset, e]

end Bost.Analytic
