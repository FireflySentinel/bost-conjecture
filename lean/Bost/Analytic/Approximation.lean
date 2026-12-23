module

public import Bost.Analytic.RelativeResolution

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped BigOperators

namespace Bost.Analytic.Approximation

universe u v u' v'


variable {C : Type u} [Category.{v} C] [Preadditive C]
  {I : Type*} {D : I → Type u'}
  [∀ i, Category.{v'} (D i)] [∀ i, Preadditive (D i)]
  (R : ∀ i, C ⥤ D i) (rank : I → ℕ) (P : ObjectProperty C)

structure Stage (A : C) (n : ℕ) where
  X : C
  generated : P X
  e : X ⟶ A
  sec : ∀ i, (R i).obj A ⟶ (R i).obj X
  split : ∀ i, rank i ≤ n → sec i ≫ (R i).map e = 𝟙 ((R i).obj A)

structure Pair (X Y : C) where
  obj : C
  l : X ⟶ obj
  r : Y ⟶ obj
  desc : ∀ {Z : C}, (X ⟶ Z) → (Y ⟶ Z) → (obj ⟶ Z)
  left : ∀ {Z : C} (f : X ⟶ Z) (g : Y ⟶ Z), l ≫ desc f g = f
  right : ∀ {Z : C} (f : X ⟶ Z) (g : Y ⟶ Z), r ≫ desc f g = g

structure Presentation where
  replace : ∀ (A : C) (n : ℕ), Stage R rank P A n
  kernel : ∀ {X A : C} (e : X ⟶ A), ∃ (K : C) (u : K ⟶ X), u ≫ e = 0 ∧
    ∀ i (a : (R i).obj X ⟶ (R i).obj X), a ≫ (R i).map e = 0 →
      ∃ k, a = k ≫ (R i).map u
  cofiber : ∀ {E X : C} (q : E ⟶ X), P E → P X → ∃ (B : C) (v : X ⟶ B),
    P B ∧ q ≫ v = 0 ∧ ∀ {A : C} (h : X ⟶ A), q ≫ h = 0 → ∃ d, h = v ≫ d
  pair : ∀ (X Y : C), Pair X Y
  closed : ∀ {X Y : C}, P X → P Y → P (pair X Y).obj

variable {R rank P} [∀ i, (R i).Additive] {A : C}

structure Next {n : ℕ} (B : Stage R rank P A n) where
  after : Stage R rank P A (n+1)
  step : B.X ⟶ after.X
  comm : step ≫ after.e = B.e
  reduces : ∀ i, rank i ≤ n → (R i).map step = (R i).map B.e ≫ after.sec i

variable (H : Presentation R rank P)

include H in
theorem next_exists {n : ℕ} (B : Stage R rank P A n) : Nonempty (Next B) := by
  obtain ⟨K,u,hu,hk⟩ := H.kernel B.e
  let E := H.replace K n
  let q := E.e ≫ u
  have hq : q ≫ B.e = 0 := by
    unfold q
    rw [Category.assoc, hu, comp_zero]
  obtain ⟨L,v,hL,hv,hl⟩ := H.cofiber q E.generated B.generated
  obtain ⟨d,hd⟩ := hl B.e hq
  let T := H.replace A (n+1)
  let J := H.pair L T.X
  let w := v ≫ J.l
  let p := J.desc d T.e
  have hw : w ≫ p = B.e := by
    unfold w p
    rw [Category.assoc, J.left, ← hd]
  let s := fun i => if rank i ≤ n then B.sec i ≫ (R i).map w else T.sec i ≫ (R i).map J.r
  have hs : ∀ i, rank i ≤ n + 1 → s i ≫ (R i).map p = 𝟙 _ := by
    intro i hi
    dsimp only [s]
    split
    · rename_i hj
      rw [Category.assoc, ← Functor.map_comp, hw, B.split i hj]
    · unfold p
      rw [Category.assoc, ← Functor.map_comp, J.right, T.split i hi]
  refine ⟨⟨⟨J.obj,H.closed hL T.generated,p,s,hs⟩,w,hw,?_⟩⟩
  intro i hi
  change (R i).map w = (R i).map B.e ≫ s i
  dsimp only [s]
  rw [ite_eq_left hi]
  let F := R i
  have he : (𝟙 _ - F.map B.e ≫ B.sec i) ≫ F.map B.e = 0 := by
    rw [sub_comp, Category.id_comp, Category.assoc, B.split i hi, Category.comp_id, sub_self]
  obtain ⟨k,hk'⟩ := hk i _ he
  have hkill : F.map u ≫ F.map w = 0 := by
    have hm := congrArg (fun a => E.sec i ≫ F.map a) hv
    unfold q at hm
    simp only [Functor.map_comp, Category.assoc, Functor.map_zero, comp_zero] at hm
    rw [← Category.assoc, E.split i hi, Category.id_comp] at hm
    unfold w
    rw [Functor.map_comp, ← Category.assoc, hm, zero_comp]
  have hc := congrArg (fun a => a ≫ F.map w) hk'
  change (𝟙 _ - F.map B.e ≫ B.sec i) ≫ F.map w = (k ≫ F.map u) ≫ F.map w at hc
  rw [Category.assoc k, hkill, comp_zero, sub_comp, Category.id_comp, sub_eq_zero,
    Category.assoc] at hc
  exact hc

def advance {n : ℕ} (B : Stage R rank P A n) : Next B :=
  Classical.choice (next_exists H B)

def stages (A : C) : (n : ℕ) → Stage R rank P A n
  | 0 => H.replace A 0
  | n + 1 => (advance H (stages A n)).after

structure Sequence (A : C) where
  X : ℕ → C
  r : ∀ n, X n ⟶ X (n+1)
  e : ∀ n, X n ⟶ A
  comm : ∀ n, r n ≫ e (n+1) = e n

namespace Sequence

variable (T : Sequence A)

def SplitAfter {E : Type*} [Category E] (F : C ⥤ E) (m : ℕ) : Prop :=
  ∃ σ : ∀ n, F.obj A ⟶ F.obj (T.X n),
    ∀ n, m ≤ n → σ n ≫ F.map (T.e n) = 𝟙 _ ∧
      F.map (T.r n) = F.map (T.e n) ≫ σ (n+1)

def later (n : ℕ) : ∀ k : ℕ, T.X n ⟶ T.X (n+k)
  | 0 => 𝟙 _
  | k+1 => later n k ≫ T.r (n+k)

omit [Preadditive C] in
theorem later_comm (n k : ℕ) : T.later n k ≫ T.e (n+k) = T.e n := by
  induction k with
  | zero => rw [later,Category.id_comp]; rfl
  | succ k ih =>
    change (T.later n k ≫ T.r (n+k)) ≫ T.e (n+k+1) = _
    rw [Category.assoc,T.comm,ih]

end Sequence

def tower (A : C) : Sequence A where
  X n := (stages H A n).X
  r n := (advance H (stages H A n)).step
  e n := (stages H A n).e
  comm n := (advance H (stages H A n)).comm

theorem tower_generated (A : C) (n : ℕ) : P ((tower H A).X n) :=
  (stages H A n).generated

theorem tower_split (A : C) (i : I) : (tower H A).SplitAfter (R i) (rank i) :=
  ⟨fun n => (stages H A n).sec i, fun n hi =>
    ⟨(stages H A n).split i hi,(advance H (stages H A n)).reduces i hi⟩⟩

end Bost.Analytic.Approximation
