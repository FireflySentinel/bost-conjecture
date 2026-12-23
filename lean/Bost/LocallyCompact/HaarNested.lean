module

public import Bost.An.Ops.Word
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Bost.LocallyCompact

structure HaarTransition (M X A : Type*) [MeasurableSpace M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] where
  measure : Measure M
  time : X → ℝ
  next : X → M → ℝ → X
  weight : X → M → A →L[ℝ] A

namespace HaarTransition

variable {M X A : Type*} [MeasurableSpace M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] (T : HaarTransition M X A)

def density (x : X) (f : M → ℝ → A) (g : M) : A :=
  T.weight x g (∫ t in Ioi (T.time x), f g t)

def One (x : X) (f : M → ℝ → A) (a : A) : Prop :=
  (∀ g, IntegrableOn (f g) (Ioi (T.time x))) ∧ Integrable (T.density x f) T.measure ∧
    (∫ g, T.density x f g ∂T.measure) = a

def Iter : ℕ → X → (X → A) → A → Prop
  | 0,x,F,a => F x = a
  | n+1,x,F,a => ∃ f, T.One x f a ∧ ∀ g t, T.time x < t → Iter n (T.next x g t) F (f g t)

def Reach : ℕ → X → X → Prop
  | 0,x,y => x = y
  | n+1,x,y => ∃ g t, T.time x < t ∧ Reach n (T.next x g t) y

variable {T} {x : X} {f g : M → ℝ → A} {F G : X → A} {a b : A} {n m : ℕ}

omit [CompleteSpace A] in
theorem One.add (hf : T.One x f a) (hg : T.One x g b) :
    T.One x (fun j t => f j t+g j t) (a+b) := by
  have he (j : M) : T.density x (fun j t => f j t+g j t) j = T.density x f j+T.density x g j := by
    rw [density,density,density,integral_add (hf.1 j) (hg.1 j),map_add]
  refine ⟨fun j => (hf.1 j).add (hg.1 j),?_,?_⟩
  · rw [funext he]
    exact hf.2.1.add hg.2.1
  · simp_rw [he]
    rw [integral_add hf.2.1 hg.2.1,hf.2.2,hg.2.2]

omit [CompleteSpace A] in
theorem One.smul (hf : T.One x f a) (r : ℝ) :
    T.One x (fun j t => r • f j t) (r • a) := by
  have he (j : M) : T.density x (fun j t => r • f j t) j = r • T.density x f j := by
    rw [density,density,integral_smul,map_smul]
  refine ⟨fun j => (hf.1 j).smul r,?_,?_⟩
  · rw [funext he]
    exact hf.2.1.smul r
  · simp_rw [he]
    rw [integral_smul,hf.2.2]

omit [CompleteSpace A] in
theorem One.unique (hf : T.One x f a) (hg : T.One x g b)
    (h : ∀ j t, T.time x < t → f j t = g j t) : a = b := by
  rw [← hf.2.2,← hg.2.2]
  exact integral_congr_ae (ae_of_all _ fun j => congrArg (T.weight x j)
    (setIntegral_congr_fun measurableSet_Ioi (h j)))

omit [CompleteSpace A] in
theorem Iter.unique (hf : T.Iter n x F a) (hg : T.Iter n x F b) : a = b := by
  induction n generalizing x a b with
  | zero => rw [Iter] at hf hg; exact hf.symm.trans hg
  | succ n ih =>
    obtain ⟨f,hf,ef⟩ := hf
    obtain ⟨g,hg,eg⟩ := hg
    exact hf.unique hg fun j t h => ih (ef j t h) (eg j t h)

omit [CompleteSpace A] in
theorem Iter.congr (hf : T.Iter n x F a) (he : ∀ y, T.Reach n x y → F y = G y) :
    T.Iter n x G a := by
  induction n generalizing x a with
  | zero => exact (he x rfl).symm.trans hf
  | succ n ih =>
    obtain ⟨f,hf,ef⟩ := hf
    exact ⟨f,hf,fun j t h => ih (ef j t h) fun y hy => he y ⟨j,t,h,hy⟩⟩

omit [CompleteSpace A] in
theorem Iter.bind (hf : T.Iter n x F a) (hg : ∀ y, T.Reach n x y → T.Iter m y G (F y)) :
    T.Iter (n+m) x G a := by
  induction n generalizing x a with
  | zero => rw [Iter] at hf; rw [zero_add,← hf]; exact hg _ rfl
  | succ n ih =>
    rw [Nat.succ_add,Iter]
    obtain ⟨f,hf,ef⟩ := hf
    exact ⟨f,hf,fun j t h => ih (ef j t h) fun y hy => hg y ⟨j,t,h,hy⟩⟩

omit [CompleteSpace A] in
theorem Iter.add (hf : T.Iter n x F a) (hg : T.Iter n x G b) :
    T.Iter n x (fun y => F y+G y) (a+b) := by
  induction n generalizing x a b with
  | zero => rw [Iter] at hf hg ⊢; rw [hf,hg]
  | succ n ih =>
    obtain ⟨f,hf,ef⟩ := hf
    obtain ⟨g,hg,eg⟩ := hg
    exact ⟨_,hf.add hg,fun j t h => ih (ef j t h) (eg j t h)⟩

omit [CompleteSpace A] in
theorem Iter.smul (hf : T.Iter n x F a) (r : ℝ) :
    T.Iter n x (fun y => r • F y) (r • a) := by
  induction n generalizing x a with
  | zero => rw [Iter] at hf ⊢; rw [hf]
  | succ n ih =>
    obtain ⟨f,hf,ef⟩ := hf
    exact ⟨_,hf.smul r,fun j t h => ih (ef j t h)⟩

theorem Iter.zsmul (hf : T.Iter n x F a) (r : ℤ) :
    T.Iter n x (fun y => r • F y) (r • a) := by
  simpa only [Int.cast_smul_eq_zsmul] using hf.smul (r:ℝ)

theorem Iter.sub (hf : T.Iter n x F a) (hg : T.Iter n x G b) :
    T.Iter n x (fun y => F y-G y) (a-b) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (hg.smul (-1))

omit [CompleteSpace A] in
theorem Iter.zero (T : HaarTransition M X A) (n : ℕ) (x : X) : T.Iter n x (fun _ => 0) 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h : T.density x (fun _ _ => 0) = 0 := by
      funext j
      simp only [density,integral_zero,map_zero,Pi.zero_apply]
    refine ⟨fun _ _ => 0,⟨fun _ => (integrable_zero ℝ A volume).integrableOn,?_,?_⟩,fun _ _ _ => ih _⟩
    · rw [h]
      exact integrable_zero _ _ _
    · simp only [h,Pi.zero_apply,integral_zero]

theorem Iter.sum {ι : Type*} {s : Finset ι} {F : ι → X → A} {a : ι → A}
    (h : ∀ i ∈ s, T.Iter n x (F i) (a i)) :
    T.Iter n x (fun y => ∑ i ∈ s, F i y) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Iter.zero T n x
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end HaarTransition
end Bost.LocallyCompact
