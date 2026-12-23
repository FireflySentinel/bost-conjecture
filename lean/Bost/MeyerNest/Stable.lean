module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Quotient.Preadditive
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Tactic.Ring
public import Mathlib.CategoryTheory.Shift.Basic

@[expose] public section

namespace Bost.MeyerNest.Stable

open CategoryTheory DirectSum

universe v u

variable {K : Type u} [Category.{v} K] [Preadditive K] (S : K ⥤ K) [S.Additive]

def iterObj : ℕ → K → K
  | 0, A => A
  | k + 1, A => S.obj (iterObj k A)

omit [Preadditive K] [S.Additive] in
theorem iterObj_add (A : K) (a k : ℕ) : iterObj S (a + k) A = iterObj S k (iterObj S a A) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg S.obj ih

omit [Preadditive K] [S.Additive] in
theorem iterObj_congr {A : K} {m n : ℕ} (h : m = n) : iterObj S m A = iterObj S n A := by
  rw [h]

def liftHom {A B : K} {a b : ℕ} :
    (k : ℕ) → (iterObj S a A ⟶ iterObj S b B) → (iterObj S (a + k) A ⟶ iterObj S (b + k) B)
  | 0, x => x
  | k + 1, x => S.map (liftHom k x)

variable {S}

omit [Preadditive K] in
theorem heq_comp {X X' Y Y' Z Z' : K} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (hf : f ≍ f') (hg : g ≍ g') :
    f ≫ g ≍ f' ≫ g' := by
  subst hX hY hZ
  rw [eq_of_heq hf, eq_of_heq hg]

omit [Preadditive K] [S.Additive] in
theorem heq_map {X X' Y Y' : K} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hf : f ≍ f') : S.map f ≍ S.map f' := by
  subst hX hY
  rw [eq_of_heq hf]

omit [Preadditive K] in
theorem eqToHom_heq_id {X Y : K} (h : X = Y) : eqToHom h ≍ 𝟙 X := by
  subst h
  rfl

omit [Preadditive K] in
theorem eqToHom_comp₃_heq_id {X Y Z W V : K} (h₁ : X = Y) (h₂ : Y = Z) (h₃ : Z = W) (h₄ : X = V) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ ≍ 𝟙 V := by
  subst h₁ h₂ h₃ h₄
  simp

omit [Preadditive K] in
theorem id_heq_id {X Y : K} (h : X = Y) : 𝟙 X ≍ 𝟙 Y := by
  subst h
  rfl

omit [Preadditive K] in
theorem heq_eqToHom_comp {X Y Z X' Z' : K} (h : X = Y) {g : Y ⟶ Z} {g' : X' ⟶ Z'} (hg : g ≍ g') :
    eqToHom h ≫ g ≍ g' := by
  subst h
  simpa using hg

omit [Preadditive K] in
theorem heq_comp_eqToHom {X Y Z X' Z' : K} (h : Y = Z) {g : X ⟶ Y} {g' : X' ⟶ Z'} (hg : g ≍ g') :
    g ≫ eqToHom h ≍ g' := by
  subst h
  simpa using hg

omit [Preadditive K] [S.Additive] in
theorem liftHom_zero {A B : K} {a b : ℕ} (x : iterObj S a A ⟶ iterObj S b B) :
    liftHom S 0 x = x := rfl

omit [Preadditive K] [S.Additive] in
theorem liftHom_succ {A B : K} {a b : ℕ} (k : ℕ) (x : iterObj S a A ⟶ iterObj S b B) :
    liftHom S (k + 1) x = S.map (liftHom S k x) := rfl

omit [Preadditive K] [S.Additive] in
theorem liftHom_comp {A B C : K} {a b c : ℕ} (k : ℕ) (x : iterObj S a A ⟶ iterObj S b B)
    (y : iterObj S b B ⟶ iterObj S c C) :
    liftHom S k (x ≫ y) = liftHom S k x ≫ liftHom S k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show S.map (liftHom S k (x ≫ y)) = S.map (liftHom S k x) ≫ S.map (liftHom S k y)
    rw [ih, Functor.map_comp]

theorem liftHom_add {A B : K} {a b : ℕ} (k : ℕ) (x y : iterObj S a A ⟶ iterObj S b B) :
    liftHom S k (x + y) = liftHom S k x + liftHom S k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show S.map (liftHom S k (x + y)) = S.map (liftHom S k x) + S.map (liftHom S k y)
    rw [ih, Functor.map_add]

theorem liftHom_zsmul {A B : K} {a b : ℕ} (k : ℕ) (n : ℤ) (x : iterObj S a A ⟶ iterObj S b B) :
    liftHom S k (n • x) = n • liftHom S k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show S.map (liftHom S k (n • x)) = n • S.map (liftHom S k x)
    rw [ih, Functor.map_zsmul]

theorem liftHom_zero' {A B : K} {a b : ℕ} (k : ℕ) :
    liftHom S k (0 : iterObj S a A ⟶ iterObj S b B) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show S.map (liftHom S k 0) = 0
    rw [ih, Functor.map_zero]

omit [Preadditive K] [S.Additive] in
theorem liftHom_id {A : K} {a : ℕ} (k : ℕ) : liftHom S k (𝟙 (iterObj S a A)) = 𝟙 _ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show S.map (liftHom S k (𝟙 _)) = 𝟙 (S.obj (iterObj S (a + k) A))
    rw [ih, S.map_id]

omit [Preadditive K] [S.Additive] in
theorem liftHom_eqToHom {A B : K} {a b : ℕ} (k : ℕ) (h : iterObj S a A = iterObj S b B) :
    liftHom S k (eqToHom h) ≍ 𝟙 (iterObj S (a + k) A) := by
  induction k with
  | zero => exact eqToHom_heq_id h
  | succ k ih =>
    rw [liftHom_succ]
    have e : iterObj S (b + k) B = iterObj S (a + k) A := by
      rw [iterObj_add, iterObj_add, h]
    exact (heq_map rfl e ih).trans (heq_of_eq (S.map_id _))

omit [Preadditive K] [S.Additive] in
theorem liftHom_eqToHom' {A B : K} {a b : ℕ} (k : ℕ) (h : iterObj S a A = iterObj S b B) :
    liftHom S k (eqToHom h) = eqToHom (by rw [iterObj_add, iterObj_add, h]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show S.map (liftHom S k (eqToHom h)) = _
    rw [ih, eqToHom_map]
    rfl

omit [Preadditive K] [S.Additive] in
theorem liftHom_congr {A B : K} {a b : ℕ} {k k' : ℕ} (h : k = k')
    (x : iterObj S a A ⟶ iterObj S b B) : liftHom S k x ≍ liftHom S k' x := by
  subst h
  rfl

omit [Preadditive K] [S.Additive] in
theorem liftHom_liftHom {A B : K} {a b : ℕ} (j k : ℕ) (x : iterObj S a A ⟶ iterObj S b B) :
    liftHom S j (liftHom S k x) ≍ liftHom S (k + j) x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [liftHom_succ]
    exact heq_map (iterObj_congr S (Nat.add_assoc a k j)) (iterObj_congr S (Nat.add_assoc b k j)) ih

variable (S)

abbrev Amb (A B : K) := ⨁ p : ℕ × ℕ, (iterObj S p.1 A ⟶ iterObj S p.2 B)

def compGen {A B C : K} (p q : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (y : iterObj S q.1 B ⟶ iterObj S q.2 C) :
    iterObj S (p.1 + q.1) A ⟶ iterObj S (q.2 + p.2) C :=
  liftHom S q.1 x ≫ eqToHom (congrArg (fun k => iterObj S k B) (Nat.add_comm p.2 q.1)) ≫
    liftHom S p.2 y

variable {S}

omit [S.Additive] in
theorem of_heq {A B : K} {p p' : ℕ × ℕ} (h : p = p') {x : iterObj S p.1 A ⟶ iterObj S p.2 B}
    {x' : iterObj S p'.1 A ⟶ iterObj S p'.2 B} (hx : x ≍ x') :
    DirectSum.of (fun p : ℕ × ℕ => iterObj S p.1 A ⟶ iterObj S p.2 B) p x =
      DirectSum.of (fun p : ℕ × ℕ => iterObj S p.1 A ⟶ iterObj S p.2 B) p' x' := by
  subst h
  rw [eq_of_heq hx]

theorem compGen_add_left {A B C : K} (p q : ℕ × ℕ) (x x' : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (y : iterObj S q.1 B ⟶ iterObj S q.2 C) :
    compGen S p q (x + x') y = compGen S p q x y + compGen S p q x' y := by
  simp only [compGen, liftHom_add, Preadditive.add_comp]

theorem compGen_add_right {A B C : K} (p q : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (y y' : iterObj S q.1 B ⟶ iterObj S q.2 C) :
    compGen S p q x (y + y') = compGen S p q x y + compGen S p q x y' := by
  simp only [compGen, liftHom_add, Preadditive.comp_add]

theorem compGen_zero_left {A B C : K} (p q : ℕ × ℕ) (y : iterObj S q.1 B ⟶ iterObj S q.2 C) :
    compGen S p q (0 : iterObj S p.1 A ⟶ iterObj S p.2 B) y = 0 := by
  simp only [compGen, liftHom_zero', Limits.zero_comp]

theorem compGen_zero_right {A B C : K} (p q : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B) :
    compGen S p q x (0 : iterObj S q.1 B ⟶ iterObj S q.2 C) = 0 := by
  simp only [compGen, liftHom_zero', Limits.comp_zero]

variable (S)

def compRight {A B C : K} (p : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B) :
    Amb S B C →+ Amb S A C :=
  DirectSum.toAddMonoid fun q =>
    { toFun := fun y => DirectSum.of _ (p.1 + q.1, q.2 + p.2) (compGen S p q x y)
      map_zero' := by rw [compGen_zero_right, map_zero]
      map_add' := fun y y' => by rw [compGen_add_right, map_add] }

def ambComp {A B C : K} : Amb S A B →+ Amb S B C →+ Amb S A C :=
  DirectSum.toAddMonoid fun p =>
    { toFun := fun x => compRight S p x
      map_zero' := by
        apply DirectSum.addHom_ext
        intro q y
        simp only [compRight, DirectSum.toAddMonoid_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          compGen_zero_left, map_zero, AddMonoidHom.zero_apply]
      map_add' := fun x x' => by
        apply DirectSum.addHom_ext
        intro q y
        simp only [compRight, DirectSum.toAddMonoid_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          compGen_add_left, map_add, AddMonoidHom.add_apply] }

theorem ambComp_of_of {A B C : K} (p q : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (y : iterObj S q.1 B ⟶ iterObj S q.2 C) :
    ambComp S (DirectSum.of _ p x) (DirectSum.of _ q y) =
      DirectSum.of _ (p.1 + q.1, q.2 + p.2) (compGen S p q x y) := by
  simp [ambComp, compRight, DirectSum.toAddMonoid_of]

omit [Preadditive K] [S.Additive] in
theorem compGen_assoc {A B C D : K} (p q r : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (y : iterObj S q.1 B ⟶ iterObj S q.2 C) (z : iterObj S r.1 C ⟶ iterObj S r.2 D) :
    compGen S (p.1 + q.1, q.2 + p.2) r (compGen S p q x y) z ≍
      compGen S p (q.1 + r.1, r.2 + q.2) x (compGen S q r y z) := by
  simp only [compGen, liftHom_comp, liftHom_eqToHom', Category.assoc]
  refine heq_comp (iterObj_congr S ?_) (iterObj_congr S ?_) (iterObj_congr S ?_)
    (liftHom_liftHom _ _ _) ?_
  rotate_left 3
  · refine heq_eqToHom_comp _ (HEq.symm (heq_eqToHom_comp _ ?_))
    refine heq_comp (iterObj_congr S ?_) (iterObj_congr S ?_) (iterObj_congr S ?_)
      ((liftHom_liftHom _ _ _).trans ((liftHom_congr ?_ _).trans (liftHom_liftHom _ _ _).symm)) ?_
    rotate_left 4
    · refine heq_eqToHom_comp _ (HEq.symm (heq_eqToHom_comp _ ?_))
      exact (liftHom_liftHom _ _ _).symm
    all_goals omega
  all_goals omega

theorem ambComp_assoc {A B C D : K} (f : Amb S A B) (g : Amb S B C) (h : Amb S C D) :
    ambComp S (ambComp S f g) h = ambComp S f (ambComp S g h) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | of p x =>
    induction g using DirectSum.induction_on with
    | zero => simp
    | add g g' hg hg' => simp [hg, hg']
    | of q y =>
      induction h using DirectSum.induction_on with
      | zero => simp
      | add h h' hh hh' => simp [hh, hh']
      | of r z =>
        rw [ambComp_of_of, ambComp_of_of, ambComp_of_of, ambComp_of_of]
        exact of_heq (by ext <;> simp <;> omega) (compGen_assoc S p q r x y z)

def ambId (A : K) : Amb S A A := DirectSum.of _ (0, 0) (𝟙 (iterObj S 0 A))

theorem ambId_comp {A B : K} (f : Amb S A B) : ambComp S (ambId S A) f = f := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | of q y =>
    rw [ambId, ambComp_of_of]
    refine of_heq (by ext <;> simp) ?_
    simp only [compGen]
    rw [liftHom_id]
    refine heq_of_eq_of_heq (Category.id_comp _) ?_
    refine heq_eqToHom_comp _ ?_
    rfl

theorem ambComp_id {A B : K} (f : Amb S A B) : ambComp S f (ambId S B) = f := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | of p x =>
    rw [ambId, ambComp_of_of]
    refine of_heq (by ext <;> simp) ?_
    simp only [compGen]
    rw [liftHom_id, Category.comp_id]
    exact heq_comp_eqToHom _ HEq.rfl

omit [Preadditive K] [S.Additive] in
theorem compGen_step_left {A B C : K} (p q : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (y : iterObj S q.1 B ⟶ iterObj S q.2 C) :
    compGen S (p.1 + 1, p.2 + 1) q (liftHom S 1 x) y ≍ liftHom S 1 (compGen S p q x y) := by
  simp only [compGen, liftHom_comp, liftHom_eqToHom']
  refine heq_comp (iterObj_congr S ?_) (iterObj_congr S ?_) (iterObj_congr S ?_)
    ((liftHom_liftHom (S := S) _ _ _).trans ((liftHom_congr (S := S) (Nat.add_comm 1 q.1) _).trans
      (liftHom_liftHom (S := S) _ _ _).symm)) ?_
  rotate_left 3
  · exact heq_eqToHom_comp _ (HEq.symm (heq_eqToHom_comp _ HEq.rfl))
  all_goals omega

omit [Preadditive K] [S.Additive] in
theorem compGen_step_right {A B C : K} (p q : ℕ × ℕ) (x : iterObj S p.1 B ⟶ iterObj S p.2 C)
    (y : iterObj S q.1 A ⟶ iterObj S q.2 B) :
    compGen S q (p.1 + 1, p.2 + 1) y (liftHom S 1 x) ≍ liftHom S 1 (compGen S q p y x) := by
  simp only [compGen, liftHom_comp, liftHom_eqToHom']
  refine heq_comp (iterObj_congr S ?_) (iterObj_congr S ?_) (iterObj_congr S ?_) HEq.rfl ?_
  rotate_left 3
  · refine heq_eqToHom_comp _ (HEq.symm (heq_eqToHom_comp _ ?_))
    exact (liftHom_liftHom 1 q.2 x).trans ((liftHom_congr (Nat.add_comm q.2 1) x).trans
      (liftHom_liftHom q.2 1 x).symm)
  all_goals omega

def stepSet (A B : K) : Set (Amb S A B) :=
  {f | ∃ (p : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B),
    f = DirectSum.of _ p x - DirectSum.of _ (p.1 + 1, p.2 + 1) (liftHom S 1 x)}

def stepSubgroup (A B : K) : AddSubgroup (Amb S A B) := AddSubgroup.closure (stepSet S A B)

omit [S.Additive] in
theorem of_sub_of_lift_mem {A B : K} (p : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (k : ℕ) : DirectSum.of _ p x - DirectSum.of _ (p.1 + k, p.2 + k) (liftHom S k x) ∈
      stepSubgroup S A B := by
  induction k with
  | zero =>
    rw [show (DirectSum.of _ (p.1 + 0, p.2 + 0) (liftHom S 0 x) : Amb S A B) =
      DirectSum.of _ p x from rfl, sub_self]
    exact zero_mem _
  | succ k ih =>
    have h : DirectSum.of (fun p : ℕ × ℕ => iterObj S p.1 A ⟶ iterObj S p.2 B) (p.1 + k, p.2 + k)
        (liftHom S k x) - DirectSum.of _ ((p.1 + k) + 1, (p.2 + k) + 1)
          (liftHom S 1 (liftHom S k x)) ∈ stepSubgroup S A B :=
      AddSubgroup.subset_closure ⟨(p.1 + k, p.2 + k), liftHom S k x, rfl⟩
    have := add_mem ih h
    rwa [sub_add_sub_cancel] at this

theorem ambComp_stepSubgroup_left {A B C : K} {f : Amb S A B} (hf : f ∈ stepSubgroup S A B)
    (g : Amb S B C) : ambComp S f g ∈ stepSubgroup S A C := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨p, x, rfl⟩ := hf
    induction g using DirectSum.induction_on with
    | zero => simp
    | add g g' hg hg' => rw [map_add]; exact add_mem hg hg'
    | of q y =>
      rw [map_sub, AddMonoidHom.sub_apply, ambComp_of_of, ambComp_of_of]
      have e := of_heq (A := A) (B := C) (S := S)
        (p := (p.1 + 1 + q.1, q.2 + (p.2 + 1))) (p' := ((p.1 + q.1) + 1, (q.2 + p.2) + 1))
        (by ext <;> simp <;> omega) (compGen_step_left S p q x y)
      rw [e]
      exact AddSubgroup.subset_closure ⟨_, _, rfl⟩
  | zero => simp
  | add f f' _ _ hf hf' => rw [map_add, AddMonoidHom.add_apply]; exact add_mem hf hf'
  | neg f _ hf => rw [map_neg, AddMonoidHom.neg_apply]; exact neg_mem hf

theorem ambComp_stepSubgroup_right {A B C : K} (f : Amb S A B) {g : Amb S B C}
    (hg : g ∈ stepSubgroup S B C) : ambComp S f g ∈ stepSubgroup S A C := by
  induction hg using AddSubgroup.closure_induction with
  | mem g hg =>
    obtain ⟨p, x, rfl⟩ := hg
    induction f using DirectSum.induction_on with
    | zero => simp
    | add f f' hf hf' => rw [map_add, AddMonoidHom.add_apply]; exact add_mem hf hf'
    | of q y =>
      rw [map_sub, ambComp_of_of, ambComp_of_of]
      have e := of_heq (A := A) (B := C) (S := S)
        (p := (q.1 + (p.1 + 1), (p.2 + 1) + q.2)) (p' := ((q.1 + p.1) + 1, (p.2 + q.2) + 1))
        (by ext <;> simp <;> omega) (compGen_step_right S p q x y)
      rw [e]
      exact AddSubgroup.subset_closure ⟨_, _, rfl⟩
  | zero => simp
  | add g g' _ _ hg hg' => rw [map_add]; exact add_mem hg hg'
  | neg g _ hg => rw [map_neg]; exact neg_mem hg

def degSubgroup (A B : K) (n m : ℤ) : AddSubgroup (Amb S A B) :=
  AddSubgroup.closure {f | ∃ (p : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B),
    (p.1 : ℤ) + m = p.2 + n ∧ f = DirectSum.of _ p x}

omit [S.Additive] in
theorem of_mem_degSubgroup {A B : K} {n m : ℤ} (p : ℕ × ℕ)
    (x : iterObj S p.1 A ⟶ iterObj S p.2 B) (h : (p.1 : ℤ) + m = p.2 + n) :
    DirectSum.of _ p x ∈ degSubgroup S A B n m :=
  AddSubgroup.subset_closure ⟨p, x, h, rfl⟩

theorem ambComp_mem_degSubgroup {A B C : K} {n m l : ℤ} {f : Amb S A B}
    (hf : f ∈ degSubgroup S A B n m) {g : Amb S B C} (hg : g ∈ degSubgroup S B C m l) :
    ambComp S f g ∈ degSubgroup S A C n l := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨p, x, hp, rfl⟩ := hf
    induction hg using AddSubgroup.closure_induction with
    | mem g hg =>
      obtain ⟨q, y, hq, rfl⟩ := hg
      rw [ambComp_of_of]
      exact of_mem_degSubgroup S _ _ (by push_cast; omega)
    | zero => simp
    | add g g' _ _ hg hg' => rw [map_add]; exact add_mem hg hg'
    | neg g _ hg => rw [map_neg]; exact neg_mem hg
  | zero => simp
  | add f f' _ _ hf hf' => rw [map_add, AddMonoidHom.add_apply]; exact add_mem hf hf'
  | neg f _ hf => rw [map_neg, AddMonoidHom.neg_apply]; exact neg_mem hf

omit [S.Additive] in
theorem ambId_mem_degSubgroup (A : K) (n : ℤ) : ambId S A ∈ degSubgroup S A A n n :=
  of_mem_degSubgroup S _ _ (by simp)

structure PreStab (S : K ⥤ K) where
  obj : K
  deg : ℤ

instance : Category.{v} (PreStab S) where
  Hom X Y := degSubgroup S X.obj Y.obj X.deg Y.deg
  id X := ⟨ambId S X.obj, ambId_mem_degSubgroup S X.obj X.deg⟩
  comp f g := ⟨ambComp S f.1 g.1, ambComp_mem_degSubgroup S f.2 g.2⟩
  id_comp f := Subtype.ext (ambId_comp S f.1)
  comp_id f := Subtype.ext (ambComp_id S f.1)
  assoc f g h := Subtype.ext (ambComp_assoc S f.1 g.1 h.1)

variable {S}

@[simp] theorem PreStab.comp_val {X Y Z : PreStab S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).1 = ambComp S f.1 g.1 := rfl

@[simp] theorem PreStab.id_val (X : PreStab S) : (𝟙 X : X ⟶ X).1 = ambId S X.obj := rfl

@[ext] theorem PreStab.hom_ext {X Y : PreStab S} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

instance (X Y : PreStab S) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (degSubgroup S X.obj Y.obj X.deg Y.deg))

@[simp] theorem PreStab.add_val {X Y : PreStab S} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl
@[simp] theorem PreStab.neg_val {X Y : PreStab S} (f : X ⟶ Y) : (-f).1 = -f.1 := rfl
@[simp] theorem PreStab.sub_val {X Y : PreStab S} (f g : X ⟶ Y) : (f - g).1 = f.1 - g.1 := rfl
@[simp] theorem PreStab.zero_val {X Y : PreStab S} : (0 : X ⟶ Y).1 = 0 := rfl
@[simp] theorem PreStab.zsmul_val {X Y : PreStab S} (n : ℤ) (f : X ⟶ Y) : (n • f).1 = n • f.1 :=
  rfl

instance : Preadditive (PreStab S) where
  add_comp _ _ _ f f' g := PreStab.hom_ext (by simp)
  comp_add _ _ _ f g g' := PreStab.hom_ext (by simp)

variable (S)

def rel : HomRel (PreStab S) := fun X Y f g => f.1 - g.1 ∈ stepSubgroup S X.obj Y.obj

instance : Congruence (rel S) where
  equivalence :=
    { refl := fun f => by simp [rel]
      symm := fun {f g} h => by
        have := neg_mem h
        rwa [neg_sub] at this
      trans := fun {f g h} h₁ h₂ => by
        have := add_mem h₁ h₂
        rwa [sub_add_sub_cancel] at this }
  comp_left := fun {_ _ _} f {g g'} h => by
    change ambComp S f.1 g.1 - ambComp S f.1 g'.1 ∈ _
    rw [← map_sub]
    exact ambComp_stepSubgroup_right S f.1 h
  comp_right := fun {_ _ _} {f f'} g h => by
    change ambComp S f.1 g.1 - ambComp S f'.1 g.1 ∈ _
    rw [← AddMonoidHom.sub_apply, ← map_sub]
    exact ambComp_stepSubgroup_left S h g.1

theorem rel_add {X Y : PreStab S} (f₁ f₂ g₁ g₂ : X ⟶ Y) (h₁ : rel S f₁ f₂) (h₂ : rel S g₁ g₂) :
    rel S (f₁ + g₁) (f₂ + g₂) := by
  change (f₁.1 + g₁.1) - (f₂.1 + g₂.1) ∈ _
  rw [add_sub_add_comm]
  exact add_mem h₁ h₂

abbrev Stab := Quotient (rel S)

instance : Preadditive (Stab S) := Quotient.preadditive (rel S) (fun _ _ => rel_add S)

def toStab : PreStab S ⥤ Stab S := Quotient.functor (rel S)

instance : (toStab S).Additive where
  map_add := fun {_ _ _ _} => rfl

instance : (toStab S).Full := inferInstanceAs (Quotient.functor (rel S)).Full

omit [S.Additive] in
theorem degSubgroup_sub (A B : K) (n m c : ℤ) :
    degSubgroup S A B (n - c) (m - c) = degSubgroup S A B n m := by
  unfold degSubgroup
  congr 1
  ext f
  constructor
  · rintro ⟨p, x, h, rfl⟩
    exact ⟨p, x, by omega, rfl⟩
  · rintro ⟨p, x, h, rfl⟩
    exact ⟨p, x, by omega, rfl⟩

theorem negOnePow_mul_sub (c n m l : ℤ) :
    ((c * (n - m)).negOnePow : ℤ) * ((c * (m - l)).negOnePow : ℤ) = ((c * (n - l)).negOnePow : ℤ) := by
  rw [← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  ring

theorem ambComp_zsmul_left {A B C : K} (z : ℤ) (f : Amb S A B) (g : Amb S B C) :
    ambComp S (z • f) g = z • ambComp S f g := by
  rw [map_zsmul]
  rfl

theorem ambComp_zsmul_right {A B C : K} (z : ℤ) (f : Amb S A B) (g : Amb S B C) :
    ambComp S f (z • g) = z • ambComp S f g :=
  map_zsmul _ _ _

def shiftPre (c : ℤ) : PreStab S ⥤ PreStab S where
  obj X := ⟨X.obj, X.deg - c⟩
  map {X Y} f := ⟨((c * (X.deg - Y.deg)).negOnePow : ℤ) • f.1, by
    rw [degSubgroup_sub]
    exact zsmul_mem f.2 _⟩
  map_id X := PreStab.hom_ext (by simp)
  map_comp {X Y Z} f g := PreStab.hom_ext (by
    change ((c * (X.deg - Z.deg)).negOnePow : ℤ) • ambComp S f.1 g.1 =
      ambComp S (((c * (X.deg - Y.deg)).negOnePow : ℤ) • f.1) (((c * (Y.deg - Z.deg)).negOnePow : ℤ) • g.1)
    rw [ambComp_zsmul_left, ambComp_zsmul_right, smul_smul, negOnePow_mul_sub])

variable {S}

theorem PreStab.hom_heq {A B : K} {n n' m m' : ℤ} (hn : n = n') (hm : m = m')
    (f : (⟨A, n⟩ : PreStab S) ⟶ ⟨B, m⟩) (g : (⟨A, n'⟩ : PreStab S) ⟶ ⟨B, m'⟩) (h : f.1 = g.1) :
    f ≍ g := by
  subst hn hm
  exact heq_of_eq (PreStab.hom_ext h)

variable (S)

theorem shiftPre_zero : shiftPre S 0 = 𝟭 (PreStab S) := by
  fapply Functor.hext
  · rintro ⟨A, n⟩
    simp [shiftPre]
  · rintro ⟨A, n⟩ ⟨B, m⟩ f
    exact PreStab.hom_heq (by simp) (by simp) _ _ (by simp [shiftPre])

theorem shiftPre_add (a b : ℤ) : shiftPre S (a + b) = shiftPre S a ⋙ shiftPre S b := by
  fapply Functor.hext
  · rintro ⟨A, n⟩
    simp only [shiftPre, Functor.comp_obj, PreStab.mk.injEq, true_and]
    ring
  · rintro ⟨A, n⟩ ⟨B, m⟩ f
    refine PreStab.hom_heq (by simp only [shiftPre]; ring) (by simp only [shiftPre]; ring) _ _ ?_
    simp only [shiftPre, Functor.comp_map, smul_smul]
    congr 1
    rw [← Units.val_mul, ← Int.negOnePow_add]
    congr 2
    ring

theorem rel_shiftPre (c : ℤ) {X Y : PreStab S} {f g : X ⟶ Y} (h : rel S f g) :
    rel S ((shiftPre S c).map f) ((shiftPre S c).map g) := by
  have := zsmul_mem h ((c * (X.deg - Y.deg)).negOnePow : ℤ)
  rw [smul_sub] at this
  exact this

def shiftStab (c : ℤ) : Stab S ⥤ Stab S :=
  CategoryTheory.Quotient.lift (rel S) (shiftPre S c ⋙ toStab S)
    (fun _ _ _ _ h => CategoryTheory.Quotient.sound (rel S) (rel_shiftPre S c h))

theorem toStab_comp_shiftStab (c : ℤ) : toStab S ⋙ shiftStab S c = shiftPre S c ⋙ toStab S :=
  CategoryTheory.Quotient.lift_spec _ _ _

theorem shiftStab_zero : shiftStab S 0 = 𝟭 (Stab S) := by
  apply CategoryTheory.Quotient.lift_unique'
  change toStab S ⋙ shiftStab S 0 = toStab S ⋙ 𝟭 _
  rw [toStab_comp_shiftStab, shiftPre_zero]
  rfl

theorem shiftStab_add (a b : ℤ) : shiftStab S (a + b) = shiftStab S a ⋙ shiftStab S b := by
  apply CategoryTheory.Quotient.lift_unique'
  change toStab S ⋙ shiftStab S (a + b) = toStab S ⋙ (shiftStab S a ⋙ shiftStab S b)
  rw [toStab_comp_shiftStab, shiftPre_add, ← Functor.assoc, toStab_comp_shiftStab,
    Functor.assoc (shiftPre S a) (toStab S) (shiftStab S b), toStab_comp_shiftStab]
  rfl

@[reducible] def shiftCoreOfEq {C : Type*} [Category C] {M : Type*} [AddMonoid M] (F : M → C ⥤ C)
    (h₀ : F 0 = 𝟭 C) (h : ∀ a b, F (a + b) = F a ⋙ F b) : ShiftMkCore C M where
  F := F
  zero := eqToIso h₀
  add a b := eqToIso (h a b)
  assoc_hom_app a b c X := by simp [eqToHom_map]
  zero_add_hom_app a X := by simp [eqToHom_map]
  add_zero_hom_app a X := by simp

instance : HasShift (Stab S) ℤ :=
  hasShiftMk (Stab S) ℤ (shiftCoreOfEq (shiftStab S) (shiftStab_zero S) (shiftStab_add S))

theorem shiftFunctor_eq (c : ℤ) : shiftFunctor (Stab S) c = shiftStab S c := rfl

instance (c : ℤ) : (shiftFunctor (Stab S) c).Additive where
  map_add := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩ ⟨g⟩
    change (toStab S).map ((shiftPre S c).map (f + g)) =
      (toStab S).map ((shiftPre S c).map f) + (toStab S).map ((shiftPre S c).map g)
    rw [← Functor.map_add]
    congr 1
    exact PreStab.hom_ext (by simp only [shiftPre]; exact smul_add _ _ _)

def mk (A : K) (n : ℤ) : Stab S := (toStab S).obj ⟨A, n⟩

def homOf {A B : K} {n m : ℤ} (p : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (h : (p.1 : ℤ) + m = p.2 + n) : mk S A n ⟶ mk S B m :=
  (toStab S).map ⟨DirectSum.of _ p x, of_mem_degSubgroup S p x h⟩

theorem homOf_comp {A B C : K} {n m l : ℤ} (p q : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (y : iterObj S q.1 B ⟶ iterObj S q.2 C) (h : (p.1 : ℤ) + m = p.2 + n)
    (h' : (q.1 : ℤ) + l = q.2 + m) :
    homOf S p x h ≫ homOf S q y h' =
      homOf S (p.1 + q.1, q.2 + p.2) (compGen S p q x y) (by push_cast; omega) := by
  exact ((toStab S).map_comp _ _).symm.trans
    (congrArg (toStab S).map (PreStab.hom_ext (ambComp_of_of S p q x y)))

theorem homOf_lift {A B : K} {n m : ℤ} (p : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (h : (p.1 : ℤ) + m = p.2 + n) (k : ℕ) :
    homOf S p x h = homOf S (p.1 + k, p.2 + k) (liftHom S k x) (by push_cast; omega) :=
  CategoryTheory.Quotient.sound (rel S) (of_sub_of_lift_mem S p x k)

theorem homOf_add {A B : K} {n m : ℤ} (p : ℕ × ℕ) (x x' : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (h : (p.1 : ℤ) + m = p.2 + n) :
    homOf S p (x + x') h = homOf S p x h + homOf S p x' h := by
  exact (congrArg (toStab S).map (PreStab.hom_ext (map_add (DirectSum.of (fun i : ℕ × ℕ => iterObj S i.1 A ⟶ iterObj S i.2 B) p) x x'))).trans
    ((toStab S).map_add)

theorem homOf_zero {A B : K} {n m : ℤ} (p : ℕ × ℕ) (h : (p.1 : ℤ) + m = p.2 + n) :
    homOf S p (0 : iterObj S p.1 A ⟶ iterObj S p.2 B) h = 0 :=
  (congrArg (toStab S).map (PreStab.hom_ext
    (map_zero (DirectSum.of (fun i : ℕ × ℕ => iterObj S i.1 A ⟶ iterObj S i.2 B) p)))).trans
    ((toStab S).map_zero _ _)

theorem homOf_neg {A B : K} {n m : ℤ} (p : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (h : (p.1 : ℤ) + m = p.2 + n) :
    homOf S p (-x) h = -homOf S p x h := by
  exact (congrArg (toStab S).map (PreStab.hom_ext (map_neg (DirectSum.of (fun i : ℕ × ℕ => iterObj S i.1 A ⟶ iterObj S i.2 B) p) x))).trans
    ((toStab S).map_neg)

theorem homOf_zsmul {A B : K} {n m : ℤ} (p : ℕ × ℕ) (z : ℤ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (h : (p.1 : ℤ) + m = p.2 + n) :
    homOf S p (z • x) h = z • homOf S p x h := by
  exact (congrArg (toStab S).map (PreStab.hom_ext (map_zsmul (DirectSum.of (fun i : ℕ × ℕ => iterObj S i.1 A ⟶ iterObj S i.2 B) p) z x))).trans
    ((toStab S).map_zsmul)

theorem homOf_congr {A B : K} {n m : ℤ} {p p' : ℕ × ℕ} (hp : p = p')
    {x : iterObj S p.1 A ⟶ iterObj S p.2 B} {x' : iterObj S p'.1 A ⟶ iterObj S p'.2 B}
    (hx : x ≍ x') (h : (p.1 : ℤ) + m = p.2 + n) (h' : (p'.1 : ℤ) + m = p'.2 + n) :
    homOf S p x h = homOf S p' x' h' := by
  subst hp
  rw [eq_of_heq hx]

theorem shift_homOf {A B : K} {n m : ℤ} (p : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (h : (p.1 : ℤ) + m = p.2 + n) (c : ℤ) :
    (homOf S p x h)⟦c⟧' =
      homOf (n := n - c) (m := m - c) S p (((c * (n - m)).negOnePow : ℤ) • x) (by omega) := by
  change (toStab S).map ((shiftPre S c).map _) = _
  exact congrArg (toStab S).map (PreStab.hom_ext (by
    simp only [shiftPre]
    exact (map_zsmul (DirectSum.of (fun i : ℕ × ℕ => iterObj S i.1 A ⟶ iterObj S i.2 B) p) _ x).symm))

theorem homOf_id (A : K) (n : ℤ) : homOf S (0, 0) (𝟙 (iterObj S 0 A)) (by simp) = 𝟙 (mk S A n) := by
  rw [homOf]
  exact (toStab S).map_id _

def incl (n : ℤ) : K ⥤ Stab S where
  obj A := mk S A n
  map {A B} f := homOf S (0, 0) f (by simp)
  map_id A := homOf_id S A n
  map_comp {A B C} f g := by
    refine Eq.trans ?_ (homOf_comp S (0, 0) (0, 0) f g (by simp) (by simp)).symm
    refine homOf_congr S rfl (heq_of_eq ?_) _ _
    simp only [compGen, eqToHom_refl, Category.id_comp]
    rfl

instance (n : ℤ) : (incl S n).Additive where
  map_add := fun {_ _ f g} => homOf_add S (0, 0) f g (by simp)

section Line

variable {A B : K} (a₀ b₀ N : ℕ)

def lineMap (q : ℕ × ℕ) :
    (iterObj S q.1 A ⟶ iterObj S q.2 B) →+ (iterObj S (a₀ + N) A ⟶ iterObj S (b₀ + N) B) :=
  if h : a₀ ≤ q.1 ∧ q.1 - a₀ ≤ N ∧ q.2 = b₀ + (q.1 - a₀) then
    { toFun := fun x => eqToHom (iterObj_congr S (by obtain ⟨h1, h2, h3⟩ := h; omega)) ≫
        liftHom S (N - (q.1 - a₀)) x ≫ eqToHom (iterObj_congr S (by obtain ⟨h1, h2, h3⟩ := h; omega))
      map_zero' := by simp [liftHom_zero']
      map_add' := fun x y => by simp [liftHom_add] }
  else 0

def lineEval : Amb S A B →+ (iterObj S (a₀ + N) A ⟶ iterObj S (b₀ + N) B) :=
  DirectSum.toAddMonoid fun q => lineMap S a₀ b₀ N q

theorem lineEval_of (q : ℕ × ℕ) (x : iterObj S q.1 A ⟶ iterObj S q.2 B) :
    lineEval S a₀ b₀ N (DirectSum.of _ q x) = lineMap S a₀ b₀ N q x :=
  DirectSum.toAddMonoid_of _ _ _

theorem lineMap_of_not {q : ℕ × ℕ} (h : ¬ (a₀ ≤ q.1 ∧ q.1 - a₀ ≤ N ∧ q.2 = b₀ + (q.1 - a₀)))
    (x : iterObj S q.1 A ⟶ iterObj S q.2 B) : lineMap S a₀ b₀ N q x = 0 := by
  rw [lineMap, dite_eq_right h]
  rfl

theorem lineMap_of_mem {j : ℕ} (hj : j ≤ N) (x : iterObj S (a₀ + j) A ⟶ iterObj S (b₀ + j) B) :
    lineMap S a₀ b₀ N (a₀ + j, b₀ + j) x ≍ liftHom S (N - j) x := by
  have h : a₀ ≤ (a₀ + j, b₀ + j).1 ∧ (a₀ + j, b₀ + j).1 - a₀ ≤ N ∧
      (a₀ + j, b₀ + j).2 = b₀ + ((a₀ + j, b₀ + j).1 - a₀) := by
    exact ⟨Nat.le_add_right _ _, by simpa using hj, by simp⟩
  rw [lineMap, dite_eq_left_of_eq_true (eq_true h)]
  refine heq_eqToHom_comp _ (heq_comp_eqToHom _ ?_)
  exact liftHom_congr (by simp) x

theorem lineEval_step_eq_zero (h₀ : a₀ = 0 ∨ b₀ = 0) (q : ℕ × ℕ)
    (x : iterObj S q.1 A ⟶ iterObj S q.2 B) :
    ∃ N₀, ∀ N ≥ N₀, lineEval S a₀ b₀ N (DirectSum.of _ q x -
      DirectSum.of _ (q.1 + 1, q.2 + 1) (liftHom S 1 x)) = 0 := by
  by_cases hq : ∃ j, q = (a₀ + j, b₀ + j)
  · obtain ⟨j, rfl⟩ := hq
    refine ⟨j + 1, fun N hN => ?_⟩
    rw [map_sub, lineEval_of, lineEval_of, sub_eq_zero]
    refine eq_of_heq ((lineMap_of_mem S a₀ b₀ N (by omega) x).trans ?_)
    refine HEq.symm ((lineMap_of_mem S a₀ b₀ N (j := j + 1) (by omega) (liftHom S 1 x)).trans ?_)
    exact (liftHom_liftHom _ _ _).trans (liftHom_congr (by omega) _)
  · refine ⟨0, fun N _ => ?_⟩
    rw [map_sub, lineEval_of, lineEval_of, lineMap_of_not, lineMap_of_not, sub_zero]
    · rintro ⟨h1, -, h3⟩
      simp only at h1 h3
      exact hq ⟨q.1 - a₀, Prod.ext (by simp; omega) (by simp; omega)⟩
    · rintro ⟨h1, -, h3⟩
      exact hq ⟨q.1 - a₀, Prod.ext (by simp; omega) (by simp; omega)⟩

theorem eventually_lineEval_eq_zero (h₀ : a₀ = 0 ∨ b₀ = 0) {g : Amb S A B}
    (hg : g ∈ stepSubgroup S A B) : ∃ N₀, ∀ N ≥ N₀, lineEval S a₀ b₀ N g = 0 := by
  induction hg using AddSubgroup.closure_induction with
  | mem g hg =>
    obtain ⟨q, x, rfl⟩ := hg
    exact lineEval_step_eq_zero S a₀ b₀ h₀ q x
  | zero => exact ⟨0, fun N _ => map_zero _⟩
  | add g g' _ _ hg hg' =>
    obtain ⟨N₁, h₁⟩ := hg
    obtain ⟨N₂, h₂⟩ := hg'
    exact ⟨max N₁ N₂, fun N hN => by
      rw [map_add, h₁ N (le_of_max_le_left hN), h₂ N (le_of_max_le_right hN), add_zero]⟩
  | neg g _ hg =>
    obtain ⟨N₁, h₁⟩ := hg
    exact ⟨N₁, fun N hN => by rw [map_neg, h₁ N hN, neg_zero]⟩

end Line

theorem eq_zero_of_heq {X X' Y Y' : K} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : f ≍ g) (hf : f = 0) : g = 0 := by
  subst hX hY
  rw [← eq_of_heq h, hf]

theorem eventually_eq_zero_of_of_mem {A B : K} (a₀ b₀ j : ℕ) (h₀ : a₀ = 0 ∨ b₀ = 0)
    (x : iterObj S (a₀ + j) A ⟶ iterObj S (b₀ + j) B)
    (h : DirectSum.of (fun i : ℕ × ℕ => iterObj S i.1 A ⟶ iterObj S i.2 B) (a₀ + j, b₀ + j) x ∈
      stepSubgroup S A B) : ∃ k, liftHom S k x = 0 := by
  obtain ⟨N₀, hN⟩ := eventually_lineEval_eq_zero S a₀ b₀ h₀ h
  have key := hN (N₀ + j) (by omega)
  rw [lineEval_of] at key
  exact ⟨N₀ + j - j, eq_zero_of_heq (iterObj_congr S (by omega)) (iterObj_congr S (by omega))
    (lineMap_of_mem S a₀ b₀ (N₀ + j) (by omega) x) key⟩

theorem homOf_eventually_eq_zero {A B : K} {n m : ℤ} (a₀ b₀ j : ℕ)
    (h₀ : a₀ = 0 ∨ b₀ = 0)
    (x : iterObj S (a₀ + j) A ⟶ iterObj S (b₀ + j) B)
    (h : ((a₀ + j : ℕ) : ℤ) + m = (b₀ + j : ℕ) + n)
    (hz : homOf S (a₀+j,b₀+j) x h = 0) : ∃ k, liftHom S k x = 0 := by
  have h' : rel S _ _ := (CategoryTheory.Quotient.functor_map_eq_iff (rel S) _ _).1
    (hz.trans ((toStab S).map_zero _ _).symm)
  have h'' : DirectSum.of (fun i : ℕ × ℕ => iterObj S i.1 A ⟶ iterObj S i.2 B) (a₀+j,b₀+j) x ∈
      stepSubgroup S A B := by
    have := h'
    simp only [rel, PreStab.zero_val, sub_zero] at this
    exact this
  exact eventually_eq_zero_of_of_mem S a₀ b₀ j h₀ x h''

theorem homOf_eventually_eq {A B : K} {n m : ℤ} (a₀ b₀ j : ℕ)
    (h₀ : a₀ = 0 ∨ b₀ = 0)
    (x y : iterObj S (a₀ + j) A ⟶ iterObj S (b₀ + j) B)
    (h : ((a₀ + j : ℕ) : ℤ) + m = (b₀ + j : ℕ) + n)
    (he : homOf S (a₀+j,b₀+j) x h = homOf S (a₀+j,b₀+j) y h) :
    ∃ k, liftHom S k x = liftHom S k y := by
  have hz : homOf S (a₀+j,b₀+j) (x - y) h = 0 := by
    rw [sub_eq_add_neg, homOf_add, homOf_neg, he, add_neg_cancel]
  obtain ⟨k,hk⟩ := homOf_eventually_eq_zero S a₀ b₀ j h₀ _ h hz
  have hsub : liftHom S k (x-y) = liftHom S k x - liftHom S k y := by
    rw [sub_eq_add_neg, sub_eq_add_neg, liftHom_add, ← neg_one_zsmul, liftHom_zsmul, neg_one_zsmul]
  rw [hsub] at hk
  exact ⟨k, sub_eq_zero.mp hk⟩

theorem liftHom_eq_zero [S.Faithful] {A B : K} {a b : ℕ} (k : ℕ)
    {x : iterObj S a A ⟶ iterObj S b B} (h : liftHom S k x = 0) : x = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih
    apply S.map_injective
    rw [S.map_zero]
    exact h

theorem eq_zero_of_of_mem [S.Faithful] {A B : K} (a₀ b₀ j : ℕ) (h₀ : a₀ = 0 ∨ b₀ = 0)
    (x : iterObj S (a₀ + j) A ⟶ iterObj S (b₀ + j) B)
    (h : DirectSum.of (fun i : ℕ × ℕ => iterObj S i.1 A ⟶ iterObj S i.2 B) (a₀ + j, b₀ + j) x ∈
      stepSubgroup S A B) : x = 0 := by
  obtain ⟨N₀, hN⟩ := eventually_lineEval_eq_zero S a₀ b₀ h₀ h
  have key := hN (N₀ + j) (by omega)
  rw [lineEval_of] at key
  exact liftHom_eq_zero S _ (eq_zero_of_heq (iterObj_congr S (by omega)) (iterObj_congr S (by omega))
    (lineMap_of_mem S a₀ b₀ (N₀ + j) (by omega) x) key)

theorem homOf_eq_zero_iff [S.Faithful] {A B : K} {n m : ℤ} (p : ℕ × ℕ) (hp : p.1 = 0 ∨ p.2 = 0)
    (x : iterObj S p.1 A ⟶ iterObj S p.2 B) (h : (p.1 : ℤ) + m = p.2 + n) :
    homOf S p x h = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h' : rel S _ _ := (CategoryTheory.Quotient.functor_map_eq_iff (rel S) _ _).1
      (h.trans ((toStab S).map_zero _ _).symm)
    have h'' : DirectSum.of (fun i : ℕ × ℕ => iterObj S i.1 A ⟶ iterObj S i.2 B) p x ∈
        stepSubgroup S A B := by
      have := h'
      simp only [rel, PreStab.zero_val, sub_zero] at this
      exact this
    exact eq_zero_of_of_mem S p.1 p.2 0 hp x h''
  · rintro rfl
    exact homOf_zero S _ _

theorem homOf_inj [S.Faithful] {A B : K} {n m : ℤ} (p : ℕ × ℕ) (hp : p.1 = 0 ∨ p.2 = 0)
    {x x' : iterObj S p.1 A ⟶ iterObj S p.2 B} (h : (p.1 : ℤ) + m = p.2 + n)
    (e : homOf S p x h = homOf S p x' h) : x = x' := by
  rw [← sub_eq_zero, ← homOf_eq_zero_iff S p hp _ h, sub_eq_add_neg, homOf_add, homOf_neg, e,
    add_neg_cancel]

omit [Preadditive K] [S.Additive] in
theorem exists_liftHom_eq [S.Full] {A B : K} {a b : ℕ} (k : ℕ)
    (x : iterObj S (a + k) A ⟶ iterObj S (b + k) B) : ∃ y, liftHom S k y = x := by
  induction k with
  | zero => exact ⟨x, rfl⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih (S.preimage x)
    exact ⟨y, by rw [liftHom_succ, hy]; exact S.map_preimage _⟩

theorem homOf_move {A B : K} {n m : ℤ} (p q : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (h : (p.1 : ℤ) + m = p.2 + n) (hq₁ : p.1 ≤ q.1) (hq₂ : q.2 + p.1 = p.2 + q.1) :
    ∃ (y : iterObj S q.1 A ⟶ iterObj S q.2 B) (h' : (q.1 : ℤ) + m = q.2 + n),
      homOf S p x h = homOf S q y h' := by
  refine ⟨eqToHom (iterObj_congr S (by omega)) ≫ liftHom S (q.1 - p.1) x ≫
    eqToHom (iterObj_congr S (by omega)), by omega, ?_⟩
  rw [homOf_lift S p x h (q.1 - p.1)]
  exact homOf_congr S (Prod.ext (by simp; omega) (by simp; omega))
    (HEq.symm (heq_eqToHom_comp _ (heq_comp_eqToHom _ HEq.rfl))) _ _

theorem exists_homOf {A B : K} {n m : ℤ} (f : mk S A n ⟶ mk S B m) (N : ℕ) :
    ∃ (p : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B) (h : (p.1 : ℤ) + m = p.2 + n),
      N ≤ p.1 ∧ f = homOf S p x h := by
  obtain ⟨φ, rfl⟩ := (toStab S).map_surjective f
  obtain ⟨g, hg⟩ := φ
  revert N
  induction hg using AddSubgroup.closure_induction with
  | mem g hg =>
    obtain ⟨q, x, hq, rfl⟩ := hg
    intro N
    obtain ⟨y, h', e⟩ := homOf_move S q (q.1 + N, q.2 + N) x hq (by simp) (by simp; omega)
    exact ⟨_, y, h', by simp, e⟩
  | zero =>
    intro N
    refine ⟨(N + (n - m).toNat, N + (m - n).toNat), 0, by push_cast; omega, by simp, ?_⟩
    rw [homOf_zero]
    exact (congrArg (toStab S).map (PreStab.hom_ext (by simp))).trans ((toStab S).map_zero _ _)
  | add g g' hg hg' ih ih' =>
    intro N
    obtain ⟨p, x, h, hN, e⟩ := ih N
    obtain ⟨p', x', h', hN', e'⟩ := ih' p.1
    obtain ⟨y, h'', e''⟩ := homOf_move S p p' x h hN' (by omega)
    refine ⟨p', y + x', h', by omega, ?_⟩
    rw [homOf_add, ← e'', ← e, ← e']
    exact (toStab S).map_add (f := ⟨g, hg⟩) (g := ⟨g', hg'⟩)
  | neg g hg ih =>
    intro N
    obtain ⟨p, x, h, hN, e⟩ := ih N
    refine ⟨p, -x, h, hN, ?_⟩
    rw [homOf_neg, ← e]
    exact (toStab S).map_neg (f := ⟨g, hg⟩)

instance (n : ℤ) [S.Faithful] : (incl S n).Faithful where
  map_injective {A B} {f g} h := by
    rw [← sub_eq_zero]
    have : (incl S n).map (f - g) = 0 := by rw [Functor.map_sub, h, sub_self]
    exact (homOf_eq_zero_iff S (0, 0) (Or.inl rfl) (f - g) (by simp)).1 this

instance (n : ℤ) [S.Full] : (incl S n).Full where
  map_surjective {A B} f := by
    obtain ⟨p, x, h, -, rfl⟩ := exists_homOf S f 0
    have hp : p.1 = p.2 := by omega
    obtain ⟨y, hy⟩ := exists_liftHom_eq S (a := 0) (b := 0) p.1
      (eqToHom (iterObj_congr S (by simp)) ≫ x ≫ eqToHom (iterObj_congr S (by simp [hp])))
    refine ⟨y, ?_⟩
    change homOf S (0, 0) y (by simp) = _
    rw [homOf_lift S (0, 0) y _ p.1, hy]
    exact homOf_congr S (Prod.ext (by simp) (by simp [hp]))
      (heq_eqToHom_comp _ (heq_comp_eqToHom _ HEq.rfl)) _ _

theorem mk_deg_eq {A B : K} {n m : ℤ} (h : mk S A n = mk S B m) : n = m :=
  congrArg (fun X : Stab S => X.as.deg) h

theorem stab_eqToHom {A : K} {n n' : ℤ} (h : mk S A n = mk S A n') :
    eqToHom h = homOf S (0, 0) (𝟙 (iterObj S 0 A)) (by have := mk_deg_eq S h; simp [this]) := by
  obtain rfl := mk_deg_eq S h
  rw [eqToHom_refl, homOf_id]

theorem isZero_mk {Z : K} (hZ : Limits.IsZero Z) (n : ℤ) : Limits.IsZero (mk S Z n) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← homOf_id, ← homOf_zero S (0, 0) (by simp)]
  exact homOf_congr S rfl (heq_of_eq (hZ.eq_of_src _ _)) _ _

instance [h : Limits.HasZeroObject K] : Limits.HasZeroObject (Stab S) :=
  ⟨by obtain ⟨Z, hZ⟩ := h.zero; exact ⟨mk S Z 0, isZero_mk S hZ 0⟩⟩

theorem shiftFunctorAdd_stab (a b : ℤ) :
    shiftFunctorAdd (Stab S) a b = eqToIso (shiftStab_add S a b) := rfl

theorem shiftFunctorZero_stab : shiftFunctorZero (Stab S) ℤ = eqToIso (shiftStab_zero S) := rfl

theorem unitIso_inv_app (A : K) (n : ℤ) : (shiftEquiv (Stab S) (1 : ℤ)).unitIso.inv.app (mk S A n) =
    homOf (n := n - 1 - -1) (m := n) S (0, 0) (𝟙 _) (by omega) := by
  simp only [shiftEquiv, shiftEquiv', shiftFunctorCompIsoId, shiftFunctorAdd', shiftFunctorAdd_stab,
    shiftFunctorZero_stab, Iso.symm_inv, Iso.trans_inv, Iso.trans_hom, eqToIso.hom, eqToIso.inv,
    eqToHom_app, eqToHom_trans, Iso.symm_hom]
  exact stab_eqToHom S _

theorem counitIso_inv_app (A : K) (n : ℤ) :
    (shiftEquiv (Stab S) (1 : ℤ)).counitIso.inv.app (mk S A n) =
    homOf (n := n) (m := n - -1 - 1) S (0, 0) (𝟙 _) (by omega) := by
  simp only [shiftEquiv, shiftEquiv', shiftFunctorCompIsoId, shiftFunctorAdd', shiftFunctorAdd_stab,
    shiftFunctorZero_stab, Iso.symm_inv, Iso.trans_inv, Iso.trans_hom, eqToIso.hom, eqToIso.inv,
    eqToHom_app, eqToHom_trans]
  exact stab_eqToHom S _

theorem shiftFunctorComm_hom_app (A : K) (n : ℤ) :
    (shiftFunctorComm (Stab S) (1 : ℤ) 1).hom.app (mk S A n) = 𝟙 _ := by
  rw [shiftFunctorComm_eq_refl (C := Stab S) (1 : ℤ)]
  rfl

theorem incl_map (n : ℤ) {A B : K} (f : A ⟶ B) :
    (incl S n).map f = homOf S (0, 0) f (by simp) := rfl

theorem homOf₀_comp_homOf₀ {A B C : K} {n m l : ℤ} (f : A ⟶ B) (g : B ⟶ C)
    (h : ((0, 0) : ℕ × ℕ).1 + m = ((0, 0) : ℕ × ℕ).2 + n)
    (h' : ((0, 0) : ℕ × ℕ).1 + l = ((0, 0) : ℕ × ℕ).2 + m) :
    homOf (A := A) (B := B) S (0, 0) f h ≫ homOf (A := B) (B := C) S (0, 0) g h' =
      homOf (A := A) (B := C) S (0, 0) (f ≫ g) (by simp at h h' ⊢; omega) := by
  refine (homOf_comp S (0, 0) (0, 0) f g h h').trans ?_
  refine homOf_congr S rfl (heq_of_eq ?_) _ _
  simp only [compGen, eqToHom_refl, Category.id_comp]
  rfl

theorem homOf₀_comp_homOf₁ {A A' B : K} {n m l : ℤ} (f : A ⟶ A') (x : S.obj A' ⟶ B)
    (h : ((0, 0) : ℕ × ℕ).1 + m = ((0, 0) : ℕ × ℕ).2 + n)
    (h' : ((1, 0) : ℕ × ℕ).1 + l = ((1, 0) : ℕ × ℕ).2 + m) :
    homOf (A := A) (B := A') S (0, 0) f h ≫ homOf (A := A') (B := B) S (1, 0) x h' =
      homOf (A := A) (B := B) S (1, 0) (S.map f ≫ x) (by simp at h h' ⊢; omega) := by
  refine (homOf_comp S (0, 0) (1, 0) f x h h').trans ?_
  refine homOf_congr S rfl (heq_of_eq ?_) _ _
  simp only [compGen, eqToHom_refl, Category.id_comp]
  rfl

theorem homOf₁_comp_homOf₀ {A B B' : K} {n m l : ℤ} (x : S.obj A ⟶ B) (g : B ⟶ B')
    (h : ((1, 0) : ℕ × ℕ).1 + m = ((1, 0) : ℕ × ℕ).2 + n)
    (h' : ((0, 0) : ℕ × ℕ).1 + l = ((0, 0) : ℕ × ℕ).2 + m) :
    homOf (A := A) (B := B) S (1, 0) x h ≫ homOf (A := B) (B := B') S (0, 0) g h' =
      homOf (A := A) (B := B') S (1, 0) (x ≫ g) (by simp at h h' ⊢; omega) := by
  refine (homOf_comp S (1, 0) (0, 0) x g h h').trans ?_
  refine homOf_congr S rfl (heq_of_eq ?_) _ _
  simp only [compGen, eqToHom_refl, Category.id_comp]
  rfl

theorem homOf₁_comp_homOf₁ {A B C : K} {n m l : ℤ} (x : S.obj A ⟶ B) (y : S.obj B ⟶ C)
    (h : ((1, 0) : ℕ × ℕ).1 + m = ((1, 0) : ℕ × ℕ).2 + n)
    (h' : ((1, 0) : ℕ × ℕ).1 + l = ((1, 0) : ℕ × ℕ).2 + m) :
    homOf (A := A) (B := B) S (1, 0) x h ≫ homOf (A := B) (B := C) S (1, 0) y h' =
      homOf (A := A) (B := C) S (2, 0) (S.map x ≫ y) (by simp at h h' ⊢; omega) := by
  refine (homOf_comp S (1, 0) (1, 0) x y h h').trans ?_
  refine homOf_congr S rfl (heq_of_eq ?_) _ _
  simp only [compGen, eqToHom_refl, Category.id_comp]
  rfl

theorem shift_homOf₀ {A B : K} {n m : ℤ} (f : A ⟶ B)
    (h : ((0, 0) : ℕ × ℕ).1 + m = ((0, 0) : ℕ × ℕ).2 + n) (c : ℤ) :
    (homOf (A := A) (B := B) S (0, 0) f h)⟦c⟧' =
      homOf (A := A) (B := B) (n := n - c) (m := m - c) S (0, 0) f (by simp at h ⊢; omega) := by
  have : c * (n - m) = 0 := by simp at h; rw [show n - m = 0 by omega, mul_zero]
  refine (shift_homOf S (0, 0) f h c).trans ?_
  refine homOf_congr S rfl (heq_of_eq ?_) _ _
  rw [this, Int.negOnePow_zero, Units.val_one]
  exact one_smul _ f

theorem shift_incl (n c : ℤ) {A B : K} (f : A ⟶ B) :
    ((incl S n).map f)⟦c⟧' = (incl S (n - c)).map f := by
  refine (shift_homOf S (0, 0) f (by simp) c).trans ?_
  rw [incl_map]
  refine homOf_congr S rfl (heq_of_eq ?_) _ _
  simp only [sub_self, mul_zero, Int.negOnePow_zero, Units.val_one]
  exact one_smul _ f

theorem shift_homOf₁ {A B : K} {n m : ℤ} (x : S.obj A ⟶ B)
    (h : ((1, 0) : ℕ × ℕ).1 + m = ((1, 0) : ℕ × ℕ).2 + n) (c : ℤ) :
    (homOf (A := A) (B := B) S (1, 0) x h)⟦c⟧' =
      (c.negOnePow : ℤ) • homOf (A := A) (B := B) (n := n - c) (m := m - c) S (1, 0) x
        (by simp at h ⊢; omega) := by
  have : c * (n - m) = c := by simp at h; rw [show n - m = 1 by omega, mul_one]
  refine ((shift_homOf S (1, 0) x h c).trans (homOf_zsmul S (1, 0) _ x _)).trans ?_
  rw [this]

theorem incl_obj (n : ℤ) (A : K) : (incl S n).obj A = mk S A n := rfl

def iterIso (A : K) (k : ℕ) (n m : ℤ) (h : n = m + k) : mk S A n ≅ mk S (iterObj S k A) m where
  hom := homOf (A := A) (B := iterObj S k A) S (k, 0) (𝟙 _) (by simp [h, add_comm])
  inv := homOf (A := iterObj S k A) (B := A) S (0, k) (𝟙 _) (by simp [h, add_comm])
  hom_inv_id := by
    refine (homOf_comp S (k, 0) (0, k) _ _ _ _).trans ?_
    refine Eq.trans ?_ ((homOf_lift S (0, 0) (𝟙 (iterObj S 0 A)) (by simp) k).symm.trans
      (homOf_id S A n))
    refine homOf_congr S (Prod.ext (by simp) (by simp)) ?_ _ _
    simp only [compGen, liftHom_id]
    have hL : (liftHom S 0 (𝟙 (iterObj S k A)) :
        iterObj S ((k, 0) : ℕ × ℕ).1 A ⟶ iterObj S ((k, 0) : ℕ × ℕ).2 (iterObj S k A)) =
          eqToHom rfl := rfl
    have hR : (liftHom S 0 (𝟙 (iterObj S 0 (iterObj S k A))) :
        iterObj S ((0, k) : ℕ × ℕ).1 (iterObj S k A) ⟶ iterObj S ((0, k) : ℕ × ℕ).2 A) =
          eqToHom rfl := rfl
    rw [hL, hR]
    exact eqToHom_comp₃_heq_id _ _ _ (iterObj_congr S (by simp))
  inv_hom_id := by
    refine (homOf_comp S (0, k) (k, 0) _ _ _ _).trans ?_
    refine Eq.trans ?_ ((homOf_lift S (0, 0) (𝟙 (iterObj S 0 (iterObj S k A))) (by simp) k).symm.trans
      (homOf_id S (iterObj S k A) m))
    refine homOf_congr S (Prod.ext (by simp) (by simp)) ?_ _ _
    simp only [compGen, liftHom_id]
    have hL : (liftHom S k (𝟙 (iterObj S 0 (iterObj S k A))) :
        iterObj S (((0, k) : ℕ × ℕ).1 + k) (iterObj S k A) ⟶ iterObj S (((0, k) : ℕ × ℕ).2 + k) A) =
          eqToHom (by rw [iterObj_add, iterObj_add]; rfl) :=
      liftHom_eqToHom' (A := iterObj S k A) (B := A) (a := ((0, k) : ℕ × ℕ).1)
        (b := ((0, k) : ℕ × ℕ).2) k rfl
    have hR : (liftHom S k (𝟙 (iterObj S k A)) :
        iterObj S (((k, 0) : ℕ × ℕ).1 + k) A ⟶ iterObj S (((k, 0) : ℕ × ℕ).2 + k) (iterObj S k A)) =
          eqToHom (by rw [iterObj_add, iterObj_add]; rfl) :=
      liftHom_eqToHom' (A := A) (B := iterObj S k A) (a := ((k, 0) : ℕ × ℕ).1)
        (b := ((k, 0) : ℕ × ℕ).2) k rfl
    rw [hL, hR]
    exact eqToHom_comp₃_heq_id _ _ _ rfl

def suspIso (A : K) (n m : ℤ) (h : n = m + 1) : mk S A n ≅ mk S (S.obj A) m :=
  iterIso S A 1 n m (by simp [h])

theorem suspIso_hom (A : K) (n m : ℤ) (h : n = m + 1) :
    (suspIso S A n m h).hom =
      homOf (A := A) (B := S.obj A) S (1, 0) (𝟙 (S.obj A)) (by simp [h, add_comm]) := rfl


omit [Preadditive K] [S.Additive] in
theorem liftHom_heq {A B A' B' : K} {a b a' b' : ℕ}
    {x : iterObj S a A ⟶ iterObj S b B} {y : iterObj S a' A' ⟶ iterObj S b' B'}
    (hA : iterObj S a A = iterObj S a' A') (hB : iterObj S b B = iterObj S b' B')
    (h : x ≍ y) (k : ℕ) : liftHom S k x ≍ liftHom S k y := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [liftHom_succ, liftHom_succ]
    exact heq_map (by rw [iterObj_add, iterObj_add,hA])
      (by rw [iterObj_add, iterObj_add,hB]) ih

def EqualAfter : ℕ → {A B : K} → (A ⟶ B) → (A ⟶ B) → Prop
  | 0, _, _, f, g => f = g
  | k+1, _, _, f, g => EqualAfter k (S.map f) (S.map g)

omit [Preadditive K] [S.Additive] in
theorem equalAfter_of_liftHom (k : ℕ) {A B : K} (f g : A ⟶ B)
    (h : liftHom S (a := 0) (b := 0) k f = liftHom S (a := 0) (b := 0) k g) :
    EqualAfter S k f g := by
  induction k generalizing A B with
  | zero => exact h
  | succ k ih =>
    apply ih
    have lift_step (t : A ⟶ B) :
        liftHom S (A := S.obj A) (B := S.obj B) (a := 0) (b := 0) k (S.map t) ≍
          liftHom S (a := 0) (b := 0) (k+1) t := by
      exact (liftHom_heq S (A := S.obj A) (A' := A) (B := S.obj B) (B' := B)
        (a := 0) (a' := 1) (b := 0) (b' := 1) rfl rfl
        (y := liftHom S (a := 0) (b := 0) 1 t) HEq.rfl k).trans
        ((liftHom_liftHom (S := S) (a := 0) (b := 0) k 1 t).trans
          (liftHom_congr (S := S) (a := 0) (b := 0) (Nat.add_comm 1 k) t))
    exact eq_of_heq ((lift_step f).trans ((heq_of_eq h).trans (lift_step g).symm))

omit [Preadditive K] [S.Additive] in
theorem iterObj_succ_left (A : K) (k : ℕ) : iterObj S (k + 1) A = iterObj S k (S.obj A) := by
  rw [Nat.add_comm, iterObj_add]
  rfl

theorem homOf_susp_step {A B : K} {n : ℤ} (k : ℕ)
    (x : iterObj S (k + 1) A ⟶ iterObj S (k + 1) B) :
    homOf (A := A) (B := B) (n := n+1) (m := n+1) S (k+1,k+1) x (by simp) ≫
      (suspIso S B (n+1) n rfl).hom =
    (suspIso S A (n+1) n rfl).hom ≫
      homOf (A := S.obj A) (B := S.obj B) (n := n) (m := n) S (k,k)
      (eqToHom (iterObj_succ_left S A k).symm ≫ x ≫ eqToHom (iterObj_succ_left S B k)) (by simp) := by
  rw [suspIso_hom, suspIso_hom]
  erw [homOf_comp, homOf_comp]
  erw [homOf_lift S (1+k,k+0) _ _ 1]
  apply homOf_congr S (Prod.ext (by simp; omega) (by simp))
  simp only [compGen, liftHom_zero, liftHom_comp]
  have hB := liftHom_eqToHom' (S := S) (A := B) (B := S.obj B) (a := 1) (b := 0) (k+1) rfl
  have hA := liftHom_eqToHom' (S := S) (A := A) (B := S.obj A) (a := 1) (b := 0) k rfl
  change liftHom S (k+1) (A := B) (B := S.obj B) (a := 1) (b := 0) (𝟙 (S.obj B)) = _ at hB
  change liftHom S k (A := A) (B := S.obj A) (a := 1) (b := 0) (𝟙 (S.obj A)) = _ at hA
  erw [hB, eqToHom_trans, hA]
  simp only [liftHom_eqToHom']
  refine (heq_comp_eqToHom _ HEq.rfl).trans ?_
  exact (heq_eqToHom_comp _ (heq_eqToHom_comp _ (heq_eqToHom_comp _
    (heq_comp_eqToHom _ HEq.rfl)))).symm

theorem homOf_comp_id₀ {A B : K} {n m m' : ℤ} (p : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (h : (p.1 : ℤ) + m = p.2 + n) (h' : ((0, 0) : ℕ × ℕ).1 + m' = ((0, 0) : ℕ × ℕ).2 + m) :
    homOf S p x h ≫ homOf (A := B) (B := B) S (0, 0) (𝟙 (iterObj S 0 B)) h' =
      homOf S p x (by simp at h'; omega) := by
  obtain rfl : m = m' := by simp at h'; omega
  rw [homOf_id, Category.comp_id]

theorem homOf_id₀_comp {A B : K} {n n' m : ℤ} (p : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (h : (p.1 : ℤ) + m = p.2 + n) (h' : ((0, 0) : ℕ × ℕ).1 + n = ((0, 0) : ℕ × ℕ).2 + n') :
    homOf (A := A) (B := A) S (0, 0) (𝟙 (iterObj S 0 A)) h' ≫ homOf S p x h =
      homOf S p x (by simp at h'; omega) := by
  obtain rfl : n = n' := by simp at h'; omega
  rw [homOf_id, Category.id_comp]

theorem homOf_split {A B : K} {n m : ℤ} (p : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (h : (p.1 : ℤ) + m = p.2 + n) (k : ℤ) (hk : n = k + p.1) (hk' : m = k + p.2) :
    homOf S p x h = (iterIso S A p.1 n k hk).hom ≫ (incl S k).map x ≫ (iterIso S B p.2 m k hk').inv := by
  change homOf S p x h = homOf (A := A) (B := iterObj S p.1 A) S (p.1, 0) (𝟙 _)
      (by simp [hk, add_comm]) ≫
    homOf (A := iterObj S p.1 A) (B := iterObj S p.2 B) S (0, 0) x (by simp) ≫
    homOf (A := iterObj S p.2 B) (B := B) S (0, p.2) (𝟙 _) (by simp [hk', add_comm])
  refine Eq.symm ((congrArg _ (homOf_comp S (0, 0) (0, p.2) x (𝟙 _) _ _)).trans
    ((homOf_comp S _ _ _ _ _ _).trans (homOf_congr S (by simp) (heq_of_eq ?_) _ _)))
  simp only [compGen, eqToHom_refl, Category.id_comp]
  exact (Category.id_comp _).trans (Category.comp_id x)

end Bost.MeyerNest.Stable
