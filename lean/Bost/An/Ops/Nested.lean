import Bost.An.Ops.Itinerary

/-! # Iterated sums and integrals on successive cuts

The relation records ordinary integrability at each step. This allows
finite linear combinations to be formed before changing integration order.
-/
noncomputable section
open MeasureTheory
namespace Bost.An.Ops
variable {H X A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

structure Transition (H X A : Type*) where
  time : X → ℝ
  next : X → H → ℝ → X
  weight : X → H → A

namespace Transition
variable (T : Transition H X A)

def One (x : X) (f : H → ℝ → A) (a : A) : Prop :=
  (∀ g, IntegrableOn (f g) (Set.Ioi (T.time x))) ∧
  HasSum (fun g => T.weight x g * ∫ t in Set.Ioi (T.time x), f g t) a

def Iter : ℕ → X → (X → A) → A → Prop
  | 0,x,F,a => F x = a
  | n+1,x,F,a => ∃ f, T.One x f a ∧ ∀ g t, T.time x < t → Iter n (T.next x g t) F (f g t)

def Reach : ℕ → X → X → Prop
  | 0,x,y => x = y
  | n+1,x,y => ∃ g t, T.time x < t ∧ Reach n (T.next x g t) y

variable {T} {x : X} {f g : H → ℝ → A} {F G : X → A} {a b : A} {n m : ℕ}

theorem One.add (hf : T.One x f a) (hg : T.One x g b) :
    T.One x (fun j t => f j t + g j t) (a+b) := by
  refine ⟨fun j => (hf.1 j).add (hg.1 j), (hf.2.add hg.2).congr_fun fun j => ?_⟩
  rw [integral_add (hf.1 j) (hg.1 j),mul_add]

theorem One.smul (hf : T.One x f a) (r : ℝ) :
    T.One x (fun j t => r • f j t) (r • a) := by
  refine ⟨fun j => (hf.1 j).smul r, (hf.2.const_smul r).congr_fun fun j => ?_⟩
  rw [integral_smul,mul_smul_comm]

theorem One.unique (hf : T.One x f a) (hg : T.One x g b)
    (h : ∀ j t, T.time x < t → f j t = g j t) : a = b := by
  apply hf.2.unique
  refine hg.2.congr_fun fun j => ?_
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (h j)

theorem Iter.unique (hf : T.Iter n x F a) (hg : T.Iter n x F b) : a = b := by
  induction n generalizing x a b with
  | zero => rw [Iter] at hf hg; exact hf.symm.trans hg
  | succ n ih =>
    rw [Iter] at hf hg
    obtain ⟨f,hf,ef⟩ := hf
    obtain ⟨g,hg,eg⟩ := hg
    exact hf.unique hg fun j t h => ih (ef j t h) (eg j t h)

theorem Iter.congr (hf : T.Iter n x F a) (he : ∀ y, T.Reach n x y → F y = G y) :
    T.Iter n x G a := by
  induction n generalizing x a with
  | zero => rw [Iter] at hf ⊢; exact (he x (by rw [Reach])).symm.trans hf
  | succ n ih =>
    rw [Iter] at hf ⊢
    obtain ⟨f,hf,ef⟩ := hf
    exact ⟨f,hf,fun j t h => ih (ef j t h) fun y hy => he y (by rw [Reach]; exact ⟨j,t,h,hy⟩)⟩

theorem Iter.bind (hf : T.Iter n x F a) (hg : ∀ y, T.Reach n x y → T.Iter m y G (F y)) :
    T.Iter (n+m) x G a := by
  induction n generalizing x a with
  | zero => rw [Iter] at hf; rw [zero_add,← hf]; exact hg _ (by rw [Reach])
  | succ n ih =>
    rw [Iter] at hf
    rw [Nat.succ_add,Iter]
    obtain ⟨f,hf,ef⟩ := hf
    exact ⟨f,hf,fun j t h => ih (ef j t h) fun y hy => hg y (by rw [Reach]; exact ⟨j,t,h,hy⟩)⟩

theorem Iter.add (hf : T.Iter n x F a) (hg : T.Iter n x G b) :
    T.Iter n x (fun y => F y + G y) (a+b) := by
  induction n generalizing x a b with
  | zero => rw [Iter] at hf hg ⊢; rw [hf,hg]
  | succ n ih =>
    rw [Iter] at hf hg ⊢
    obtain ⟨f,hf,ef⟩ := hf
    obtain ⟨g,hg,eg⟩ := hg
    exact ⟨_,hf.add hg,fun j t h => ih (ef j t h) (eg j t h)⟩

theorem Iter.smul (hf : T.Iter n x F a) (r : ℝ) :
    T.Iter n x (fun y => r • F y) (r • a) := by
  induction n generalizing x a with
  | zero => rw [Iter] at hf ⊢; rw [hf]
  | succ n ih =>
    rw [Iter] at hf ⊢
    obtain ⟨f,hf,ef⟩ := hf
    exact ⟨_,hf.smul r,fun j t h => ih (ef j t h)⟩

theorem Iter.sub (hf : T.Iter n x F a) (hg : T.Iter n x G b) :
    T.Iter n x (fun y => F y - G y) (a-b) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem Iter.zero (T : Transition H X A) (n : ℕ) (x : X) : T.Iter n x (fun _ => 0) 0 := by
  induction n generalizing x with
  | zero => rw [Iter]
  | succ n ih =>
    rw [Iter]
    exact ⟨fun _ _ => 0,by simp [One],fun _ _ _ => ih _⟩

theorem Iter.sum {ι : Type*} {s : Finset ι} {F : ι → X → A} {a : ι → A}
    (h : ∀ i ∈ s, T.Iter n x (F i) (a i)) :
    T.Iter n x (fun y => ∑ i ∈ s, F i y) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Iter.zero T n x
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end Transition
end Bost.An.Ops
