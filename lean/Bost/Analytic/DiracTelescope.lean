module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.Orthogonal

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.Pretriangulated
open scoped BigOperators

namespace Bost.Analytic

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasCountableCoproducts C]

inductive CountableLocalizingClosure (P : ObjectProperty C) : ObjectProperty C where
  | basic {X} (h : P X) : CountableLocalizingClosure P X
  | iso {X Y} (e : X ≅ Y) (h : CountableLocalizingClosure P X) :
      CountableLocalizingClosure P Y
  | retract {X Y : C} (i : X ⟶ Y) (r : Y ⟶ X) (hr : i ≫ r = 𝟙 X)
      (h : CountableLocalizingClosure P Y) : CountableLocalizingClosure P X
  | shift {X} (n : ℤ) (h : CountableLocalizingClosure P X) :
      CountableLocalizingClosure P (X⟦n⟧)
  | cone (T : Triangle C) (hT : T ∈ distTriang C)
      (h₁ : CountableLocalizingClosure P T.obj₁) (h₂ : CountableLocalizingClosure P T.obj₂) :
      CountableLocalizingClosure P T.obj₃
  | coprod {J : Type} [Countable J] (X : J → C)
      (h : ∀ i, CountableLocalizingClosure P (X i)) : CountableLocalizingClosure P (∐ X)

def CompactForSequences (S : C) : Prop :=
  ∀ (X : ℕ → C) (f : S ⟶ ∐ X), ∃ (s : Finset ℕ) (g : ∀ i, S ⟶ X i),
    f = ∑ i ∈ s, g i ≫ Sigma.ι X i

section Telescope

variable (X : ℕ → C) (r : ∀ n, X n ⟶ X (n + 1))

private def proj (k : ℕ) : (∐ X) ⟶ X k :=
  Sigma.desc fun n => if h : n = k then eqToHom (congrArg X h) else 0

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
@[simp, reassoc] private theorem inj_proj_self (k : ℕ) :
    Sigma.ι X k ≫ proj X k = 𝟙 (X k) := by simp [proj]

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
@[simp, reassoc] private theorem inj_proj_ne {i k : ℕ} (h : i ≠ k) :
    Sigma.ι X i ≫ proj X k = 0 := by simp [proj, h]

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
private theorem zero_of_proj {S : C} (hS : CompactForSequences S)
    {f : S ⟶ ∐ X} (h : ∀ k, f ≫ proj X k = 0) : f = 0 := by
  obtain ⟨s, g, hg⟩ := hS X f
  have hz (k : ℕ) (hk : k ∈ s) : g k = 0 := by
    have hh := h k
    rw [hg, sum_comp, Finset.sum_eq_single k] at hh
    · simpa using hh
    · intro i hi hn
      simp [Category.assoc, hn]
    · intro hn
      exact (hn hk).elim
  rw [hg]
  exact Finset.sum_eq_zero (fun k hk => by simp [hz k hk])

def telescopeShift : (∐ X) ⟶ ∐ X :=
  Sigma.desc fun n => r n ≫ Sigma.ι X (n + 1)

def telescopeMap : (∐ X) ⟶ ∐ X := 𝟙 _ - telescopeShift X r

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
private theorem shift_proj_zero : telescopeShift X r ≫ proj X 0 = 0 := by
  apply Sigma.hom_ext
  intro i
  simp [telescopeShift, Category.assoc]

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
private theorem shift_proj_succ (k : ℕ) :
    telescopeShift X r ≫ proj X (k + 1) = proj X k ≫ r k := by
  apply Sigma.hom_ext
  intro i
  by_cases h : i = k
  · subst i
    simp [telescopeShift, inj_proj_self_assoc]
  · simp [telescopeShift, inj_proj_ne_assoc, h]

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
theorem telescopeMap_cancel {S : C} (hS : CompactForSequences S)
    {f : S ⟶ ∐ X} (hf : f ≫ telescopeMap X r = 0) : f = 0 := by
  have h : f = f ≫ telescopeShift X r := by
    simpa only [telescopeMap, comp_sub, Category.comp_id, sub_eq_zero] using hf
  apply zero_of_proj X hS
  intro k
  induction k with
  | zero =>
    rw [h, Category.assoc, shift_proj_zero, comp_zero]
  | succ k ih =>
    rw [h, Category.assoc, shift_proj_succ, ← Category.assoc, ih, zero_comp]

private theorem telescopeMap_shift_cancel {S : C} (hS : CompactForSequences (S⟦(-1 : ℤ)⟧))
    {f : S ⟶ (∐ X)⟦(1 : ℤ)⟧} (hf : f ≫ (telescopeMap X r)⟦(1 : ℤ)⟧' = 0) :
    f = 0 := by
  let adj := (shiftEquiv C (1 : ℤ)).symm.toAdjunction
  let e : ((S⟦(-1 : ℤ)⟧) ⟶ ∐ X) ≃ (S ⟶ (∐ X)⟦(1 : ℤ)⟧) := adj.homEquiv S (∐ X)
  have he (f : S ⟶ (∐ X)⟦(1 : ℤ)⟧) :
      e.symm (f ≫ (telescopeMap X r)⟦(1 : ℤ)⟧') = e.symm f ≫ telescopeMap X r :=
    adj.homEquiv_naturality_right_symm f (telescopeMap X r)
  have hz : e.symm (0 : S ⟶ (∐ X)⟦(1 : ℤ)⟧) = 0 := by
    change (adj.homEquiv S (∐ X)).symm 0 = 0
    simp [Adjunction.homEquiv_counit]
  have hh : e.symm f ≫ telescopeMap X r = 0 :=
    (he f).symm.trans (congrArg e.symm hf |>.trans hz)
  exact e.symm.injective ((telescopeMap_cancel X r hS hh).trans hz.symm)

variable {P : C} (v₀ : (∐ X) ⟶ P) (c : P ⟶ (∐ X)⟦(1 : ℤ)⟧)
  (hT : Triangle.mk (telescopeMap X r) v₀ c ∈ distTriang C)

include hT in
private theorem inj_telescope (n : ℕ) :
    Sigma.ι X n ≫ v₀ = r n ≫ Sigma.ι X (n + 1) ≫ v₀ := by
  have h := congrArg (fun g => Sigma.ι X n ≫ g)
    (comp_distTriang_mor_zero₁₂ _ hT)
  change Sigma.ι X n ≫ telescopeMap X r ≫ v₀ = _ at h
  rw [← Category.assoc, telescopeMap, comp_sub, Category.comp_id] at h
  rw [sub_comp, telescopeShift, Sigma.ι_comp_desc, Category.assoc, comp_zero, sub_eq_zero] at h
  exact h

include hT in
private theorem forward {S : C} (n m : ℕ) (hnm : n ≤ m) (f : S ⟶ X n) :
    ∃ g : S ⟶ X m, f ≫ Sigma.ι X n ≫ v₀ = g ≫ Sigma.ι X m ≫ v₀ := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨f, rfl⟩
  | succ m hm ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨g ≫ r m, hg.trans (by rw [Category.assoc, inj_telescope X r v₀ c hT m])⟩

include hT in
private theorem sum_single_stage {S : C} (s : Finset ℕ) (f : ∀ n, S ⟶ X n) :
    ∃ (n : ℕ) (g : S ⟶ X n), (∑ i ∈ s, f i ≫ Sigma.ι X i) ≫ v₀ =
      g ≫ Sigma.ι X n ≫ v₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨n, g, hg⟩ := ih
    obtain ⟨f₁, hf₁⟩ := forward X r v₀ c hT i (max i n) (le_max_left _ _) (f i)
    obtain ⟨f₂, hf₂⟩ := forward X r v₀ c hT n (max i n) (le_max_right _ _) g
    refine ⟨max i n, f₁ + f₂, ?_⟩
    rw [Finset.sum_insert hi, add_comp, Category.assoc, hg, hf₁, hf₂, add_comp]

include hT in
theorem telescope_single_stage {S : C} (hS : CompactForSequences S)
    (hS' : CompactForSequences (S⟦(-1 : ℤ)⟧)) (f : S ⟶ P) :
    ∃ (n : ℕ) (g : S ⟶ X n), f = g ≫ Sigma.ι X n ≫ v₀ := by
  have hf : f ≫ c = 0 := telescopeMap_shift_cancel X r hS' (by
    have hz := comp_distTriang_mor_zero₃₁ _ hT
    change c ≫ (telescopeMap X r)⟦(1 : ℤ)⟧' = 0 at hz
    rw [Category.assoc, hz, comp_zero])
  obtain ⟨g, hg⟩ := (Triangle.mk (telescopeMap X r) v₀ c).coyoneda_exact₃ hT f hf
  obtain ⟨s, φ, hφ⟩ := hS X g
  rw [hg, hφ]
  exact sum_single_stage X r v₀ c hT s φ

end Telescope

theorem CountableLocalizingClosure.coprod_countable {P : ObjectProperty C}
    {J : Type*} [Countable J] (X : J → C) (h : ∀ j, CountableLocalizingClosure P (X j)) :
    CountableLocalizingClosure P (∐ X) := by
  let e : Shrink.{0} J ≃ J := (equivShrink.{0} J).symm
  have : Countable (Shrink.{0} J) := Countable.of_equiv J (equivShrink.{0} J)
  exact .iso (Sigma.reindex e X) (.coprod (X ∘ e) fun j => h (e j))

section Approximate

variable {J : Type*} [Countable J] (S : J → C)
  [∀ (i : J) (X : C), Countable (S i ⟶ X)] (A : C)

def testObjects : ObjectProperty C := fun X => ∃ i, S i = X

private structure ApproximationStage (S : J → C) (A : C) where
  obj : C
  toTarget : obj ⟶ A
  generated : CountableLocalizingClosure (testObjects S) obj
  onto : ∀ i, Function.Surjective (fun f : S i ⟶ obj => f ≫ toTarget)

private def initialStage : ApproximationStage S A where
  obj := ∐ (fun x : Σ i : J, S i ⟶ A => S x.1)
  toTarget := Sigma.desc fun x => x.2
  generated := .coprod_countable _ (fun x => .basic ⟨x.1, rfl⟩)
  onto i f := by
    refine ⟨Sigma.ι (fun x : Σ i : J, S i ⟶ A => S x.1) ⟨i, f⟩, ?_⟩
    simp only [Sigma.ι_comp_desc]

private structure ApproximationStep {S : J → C} {A : C} (B : ApproximationStage S A) where
  next : ApproximationStage S A
  incl : B.obj ⟶ next.obj
  comm : incl ≫ next.toTarget = B.toTarget
  kill : ∀ i (g : S i ⟶ B.obj), g ≫ B.toTarget = 0 → g ≫ incl = 0

private theorem exists_step (B : ApproximationStage S A) : Nonempty (ApproximationStep B) := by
  let I := {x : Σ i : J, S i ⟶ B.obj // x.2 ≫ B.toTarget = 0}
  let E : I → C := fun x => S x.1.1
  let u : (∐ E) ⟶ B.obj := Sigma.desc fun x => x.1.2
  have hu : u ≫ B.toTarget = 0 := by
    apply Sigma.hom_ext
    intro x
    simp [u, x.property]
  obtain ⟨P, v, w, hT⟩ := distinguished_cocone_triangle u
  obtain ⟨d, hd⟩ := (Triangle.mk u v w).yoneda_exact₂ hT B.toTarget hu
  change B.toTarget = v ≫ d at hd
  have he : CountableLocalizingClosure (testObjects S) (∐ E) :=
    .coprod_countable E (fun x => .basic ⟨x.1.1, rfl⟩)
  have hP : CountableLocalizingClosure (testObjects S) P :=
    .cone (Triangle.mk u v w) hT he B.generated
  let D : ApproximationStage S A := ⟨P, d, hP, fun i f => by
    obtain ⟨g, rfl⟩ := B.onto i f
    refine ⟨g ≫ v, ?_⟩
    change (g ≫ v) ≫ d = g ≫ B.toTarget
    rw [Category.assoc, ← hd]⟩
  have huv := comp_distTriang_mor_zero₁₂ _ hT
  change u ≫ v = 0 at huv
  refine ⟨⟨D, v, hd.symm, fun i g hg => ?_⟩⟩
  have hEval : Sigma.ι E (⟨⟨i, g⟩, hg⟩ : I) ≫ u = g := Sigma.ι_comp_desc _ _
  rw [← hEval, Category.assoc, huv, comp_zero]

private def step (B : ApproximationStage S A) : ApproximationStep B :=
  Classical.choice (exists_step S A B)

private def stage : ℕ → ApproximationStage S A
  | 0 => initialStage S A
  | n + 1 => (step S A (stage n)).next

private def stageInclusion (n : ℕ) : (stage S A n).obj ⟶ (stage S A (n + 1)).obj :=
  (step S A (stage S A n)).incl

private theorem stage_comm (n : ℕ) :
    stageInclusion S A n ≫ (stage S A (n + 1)).toTarget = (stage S A n).toTarget :=
  (step S A (stage S A n)).comm

private theorem stage_kill (n : ℕ) (i : J) (g : S i ⟶ (stage S A n).obj)
    (hg : g ≫ (stage S A n).toTarget = 0) : g ≫ stageInclusion S A n = 0 :=
  (step S A (stage S A n)).kill i g hg

theorem exists_compactApproximation
    (hS : ∀ i, CompactForSequences (S i))
    (hS' : ∀ i, CompactForSequences ((S i)⟦(-1 : ℤ)⟧)) :
    ∃ (P : C) (d : P ⟶ A), CountableLocalizingClosure (testObjects S) P ∧
      ∀ i, Function.Bijective (fun f : S i ⟶ P => f ≫ d) := by
  let X := fun n => (stage S A n).obj
  let r := stageInclusion S A
  let e : (∐ X) ⟶ A := Sigma.desc fun n => (stage S A n).toTarget
  have he : telescopeMap X r ≫ e = 0 := by
    apply Sigma.hom_ext
    intro n
    simp only [telescopeMap, sub_comp, comp_sub, Category.id_comp, Category.assoc,
      telescopeShift, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, comp_zero, sub_eq_zero, e]
    exact (stage_comm S A n).symm
  obtain ⟨P, v₀, c, hT⟩ := distinguished_cocone_triangle (telescopeMap X r)
  obtain ⟨d, hd⟩ := (Triangle.mk (telescopeMap X r) v₀ c).yoneda_exact₂ hT e he
  change e = v₀ ≫ d at hd
  have hSums : CountableLocalizingClosure (testObjects S) (∐ X) :=
    .coprod X (fun n => (stage S A n).generated)
  have hd₀ (n : ℕ) : Sigma.ι X n ≫ v₀ ≫ d = (stage S A n).toTarget := by
    rw [← hd, Sigma.ι_comp_desc]
  have hzero (i : J) (f : S i ⟶ P) (hf : f ≫ d = 0) : f = 0 := by
    obtain ⟨n, g, hg⟩ := telescope_single_stage X r v₀ c hT (hS i) (hS' i) f
    have hkill : g ≫ r n = 0 := stage_kill S A n i g (by
      simpa only [hg, Category.assoc, hd₀] using hf)
    rw [hg, inj_telescope X r v₀ c hT n, ← Category.assoc g, hkill, zero_comp]
  refine ⟨P, d, .cone (Triangle.mk (telescopeMap X r) v₀ c) hT hSums hSums, fun i => ⟨?_, ?_⟩⟩
  · intro f g h
    exact sub_eq_zero.mp (hzero i (f - g) (by simpa only [sub_comp, sub_eq_zero] using h))
  · intro f
    obtain ⟨g, hg⟩ := (stage S A 0).onto i f
    exact ⟨g ≫ Sigma.ι X 0 ≫ v₀, by simpa only [Category.assoc, hd₀] using hg⟩

end Approximate

end Bost.Analytic
