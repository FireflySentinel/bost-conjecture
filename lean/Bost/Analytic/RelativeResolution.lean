module

public import Bost.Analytic.DiracTelescope
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.List

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped BigOperators

namespace Bost.Analytic.Resolution

universe u v u' v'

section SplitTelescope

variable {D : Type u} [Category.{v} D] [Preadditive D]
  {A B P : D} {X : ℕ → D}

variable (j : ∀ n, X n ⟶ B) (hB : IsColimit (Cofan.mk B j))
  (r : ∀ n, X n ⟶ X (n + 1)) (p : ∀ n, X n ⟶ A) (σ : ∀ n, A ⟶ X n)
  (hσ : ∀ n, σ n ≫ p n = 𝟙 A) (hr : ∀ n, r n = p n ≫ σ (n + 1))
  (d : B ⟶ B) (hd : ∀ n, j n ≫ d = j n - r n ≫ j (n + 1))

include hB hσ hr hd in
private theorem isIso_splitTelescope {v : B ⟶ P} (hz : d ≫ v = 0)
    (hv : Mono d → Epi v) (f : P ⟶ A)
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
  have : Epi v := hv inferInstance
  have hstep (n : ℕ) : j n ≫ v = r n ≫ j (n + 1) ≫ v := by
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

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {I : Type*} {D : I → Type u'}
  [∀ i, Category.{v'} (D i)] [∀ i, Preadditive (D i)]
  (R : ∀ i, C ⥤ D i)

structure RelativeProjectiveReplacement (P : ObjectProperty C) (A : C) where
  obj : C
  toTarget : obj ⟶ A
  generated : P obj
  sec : ∀ i, (R i).obj A ⟶ (R i).obj obj
  split : ∀ i, sec i ≫ (R i).map toTarget = 𝟙 ((R i).obj A)

variable {P₀ : ObjectProperty C}

private structure RelativeStep {A : C} (P : RelativeProjectiveReplacement R P₀ A) where
  next : RelativeProjectiveReplacement R P₀ A
  incl : P.obj ⟶ next.obj
  comm : incl ≫ next.toTarget = P.toTarget
  reduces : ∀ i, (R i).map incl = (R i).map P.toTarget ≫ next.sec i

structure Presentation (P₀ : ObjectProperty C) where
  replace : ∀ A : C, RelativeProjectiveReplacement R P₀ A
  kernel : ∀ {X A : C} (e : X ⟶ A), ∃ (K : C) (u : K ⟶ X), u ≫ e = 0 ∧
    ∀ i (a : (R i).obj X ⟶ (R i).obj X), a ≫ (R i).map e = 0 →
      ∃ k, a = k ≫ (R i).map u
  cofiber : ∀ {E X : C} (q : E ⟶ X), P₀ E → P₀ X → ∃ (B : C) (v : X ⟶ B),
    P₀ B ∧ q ≫ v = 0 ∧ (∀ {A : C} (h : X ⟶ A), q ≫ h = 0 → ∃ d, h = v ≫ d) ∧
    ∀ i, Mono ((R i).map q) → Epi ((R i).map v)

variable [∀ i, (R i).Additive] (H : Presentation R P₀)

include H in
private theorem exists_relativeStep {A : C} (P : RelativeProjectiveReplacement R P₀ A) :
    Nonempty (RelativeStep R P) := by
  obtain ⟨K, u, hu, hk⟩ := H.kernel P.toTarget
  let E := H.replace K
  let q := E.toTarget ≫ u
  have hq : q ≫ P.toTarget = 0 := by
    change (E.toTarget ≫ u) ≫ P.toTarget = 0
    rw [Category.assoc, hu, comp_zero]
  obtain ⟨B, v, hB', htime, hex, -⟩ := H.cofiber q E.generated P.generated
  obtain ⟨d, hd⟩ := hex P.toTarget hq
  let N : RelativeProjectiveReplacement R P₀ A :=
    ⟨B, d, hB', fun i => P.sec i ≫ (R i).map v, fun i => by
      rw [Category.assoc, ← Functor.map_comp, ← hd]
      exact P.split i⟩
  refine ⟨⟨N, v, hd.symm, fun i => ?_⟩⟩
  let F := R i
  have he : (𝟙 (F.obj P.obj) - F.map P.toTarget ≫ P.sec i) ≫ F.map P.toTarget = 0 := by
    rw [sub_comp, Category.id_comp, Category.assoc, P.split i, Category.comp_id, sub_self]
  obtain ⟨k, hk⟩ := hk i _ he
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
  Classical.choice (exists_relativeStep R H P)

private def relativeStage (A : C) : ℕ → RelativeProjectiveReplacement R P₀ A
  | 0 => H.replace A
  | n + 1 => (relativeStep R H (relativeStage A n)).next

private def relativeInclusion (A : C) (n : ℕ) :
    (relativeStage R H A n).obj ⟶ (relativeStage R H A (n + 1)).obj :=
  (relativeStep R H (relativeStage R H A n)).incl

private theorem relativeStage_comm (A : C) (n : ℕ) :
    relativeInclusion R H A n ≫ (relativeStage R H A (n + 1)).toTarget =
      (relativeStage R H A n).toTarget :=
  (relativeStep R H (relativeStage R H A n)).comm

private theorem relativeStage_reduces (A : C) (n : ℕ) (i : I) :
    (R i).map (relativeInclusion R H A n) =
      (R i).map (relativeStage R H A n).toTarget ≫ (relativeStage R H A (n + 1)).sec i :=
  (relativeStep R H (relativeStage R H A n)).reduces i

variable [HasCountableCoproducts C]

include H in
theorem exists_equivalence
    (hR : ∀ i, PreservesColimitsOfShape (Discrete ℕ) (R i))
    (hSum : ∀ X : ℕ → C, (∀ n, P₀ (X n)) → P₀ (∐ X))
    (A : C) : ∃ (P : C) (f : P ⟶ A), P₀ P ∧ ∀ i, IsIso ((R i).map f) := by
  let X := fun n => (relativeStage R H A n).obj
  let r := relativeInclusion R H A
  let e : (∐ X) ⟶ A := Sigma.desc fun n => (relativeStage R H A n).toTarget
  have he : telescopeMap X r ≫ e = 0 := by
    apply Sigma.hom_ext
    intro n
    simp only [telescopeMap, sub_comp, comp_sub, Category.id_comp, Category.assoc,
      telescopeShift, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, comp_zero, sub_eq_zero, e]
    exact (relativeStage_comm R H A n).symm
  have hSums := hSum X (fun n => (relativeStage R H A n).generated)
  obtain ⟨P, v, hP, hz, hex, hEpi⟩ := H.cofiber (telescopeMap X r) hSums hSums
  obtain ⟨f, hf⟩ := hex e he
  have hres (i : I) : IsIso ((R i).map f) := by
    let F := R i
    let := hR i
    let Y := fun n => F.obj (X n)
    let j := fun n => F.map (Sigma.ι X n)
    let p := fun n => F.map (relativeStage R H A n).toTarget
    let σ := fun n => (relativeStage R H A n).sec i
    let ρ := fun n => F.map (r n)
    let d := F.map (telescopeMap X r)
    have hJ : IsColimit (Cofan.mk (F.obj (∐ X)) j) :=
      (Cofan.isColimitMapCoconeEquiv F X _).toFun (isColimitOfPreserves F (coproductIsCoproduct X))
    have hσ (n : ℕ) : σ n ≫ p n = 𝟙 (F.obj A) := (relativeStage R H A n).split i
    have hr (n : ℕ) : ρ n = p n ≫ σ (n + 1) := relativeStage_reduces R H A n i
    have hd (n : ℕ) : j n ≫ d = j n - ρ n ≫ j (n + 1) := by
      change F.map (Sigma.ι X n) ≫ F.map (telescopeMap X r) =
        F.map (Sigma.ι X n) - F.map (r n) ≫ F.map (Sigma.ι X (n + 1))
      rw [← F.map_comp, ← F.map_comp, ← F.map_sub, telescopeMap, comp_sub, Category.comp_id,
        telescopeShift, Sigma.ι_comp_desc]
    have hk (n : ℕ) : j n ≫ F.map v ≫ F.map f = p n := by
      change F.map (Sigma.ι X n) ≫ F.map v ≫ F.map f =
        F.map (relativeStage R H A n).toTarget
      rw [← F.map_comp, ← hf, ← F.map_comp, Sigma.ι_comp_desc]
    exact isIso_splitTelescope j hJ ρ p σ hσ hr d hd
      (v := F.map v) (by rw [← F.map_comp, hz, F.map_zero]) (hEpi i) (F.map f) hk
  exact ⟨P, f, hP, hres⟩

end Resolution

end Bost.Analytic.Resolution
