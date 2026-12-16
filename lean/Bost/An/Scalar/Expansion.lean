import Bost.An.Scalar.Core

/-!
# Signed expansions of the segment kernels

A product is expanded before taking its coefficient, so the choice
of a subset of variables is charged only at the end.
-/

noncomputable section
namespace Bost.An.Scalar
open Gr
variable {H : Type} [Group H]

/-- A sum of at most k signed terms satisfying P. -/
inductive Expansion (P : Gr ℝ → Prop) : ℕ → Gr ℝ → Prop
  | zero : Expansion P 0 0
  | atom {u} (h : P u) : Expansion P 1 u
  | neg {u n} (h : Expansion P n u) : Expansion P n (-u)
  | add {u v n m} (h : Expansion P n u) (k : Expansion P m v) : Expansion P (n+m) (u+v)
  | mono {u n m} (h : Expansion P n u) (hn : n ≤ m) : Expansion P m u

namespace Expansion
variable {P Q R : Gr ℝ → Prop} {u v : Gr ℝ} {n m : ℕ}

theorem sub (h : Expansion P n u) (k : Expansion P m v) : Expansion P (n+m) (u-v) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem map (h : Expansion P n u) (hp : ∀ x, P x → Q x) : Expansion Q n u := by
  induction h with
  | zero => exact zero
  | atom h => exact atom (hp _ h)
  | neg _ ih => exact ih.neg
  | add _ _ ih ih' => exact ih.add ih'
  | mono _ h ih => exact ih.mono h

theorem mul_atom (h : P u) (k : Expansion Q m v)
    (ha : ∀ x y, P x → Q y → R (x*y)) : Expansion R m (u*v) := by
  induction k with
  | zero => rw [mul_zero]; exact zero
  | atom k => exact atom (ha _ _ h k)
  | neg _ ih => rw [mul_neg]; exact ih.neg
  | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'
  | mono _ hm ih => exact ih.mono hm

theorem mul (h : Expansion P n u) (k : Expansion Q m v)
    (ha : ∀ x y, P x → Q y → R (x*y)) : Expansion R (n*m) (u*v) := by
  induction h with
  | zero => rw [zero_mul,zero_mul]; exact zero
  | atom h => rw [one_mul]; exact mul_atom h k ha
  | neg _ ih => rw [neg_mul]; exact ih.neg
  | add _ _ ih ih' => rw [add_mul,add_mul]; exact ih.add ih'
  | mono _ hn ih => exact ih.mono (Nat.mul_le_mul_right _ hn)

theorem sum {α : Type*} {I : Finset α} {f : α → Gr ℝ} {k : α → ℕ}
    (h : ∀ i ∈ I, Expansion P (k i) (f i)) :
    Expansion P (∑ i ∈ I, k i) (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h _ (Finset.mem_insert_of_mem hi)))

theorem bound {F : Frame H} {c D : ℝ} (h : Expansion P n u)
    (hc : 1 ≤ c) (hD : 0 ≤ D) (ha : ∀ x, P x → F.Bound c D x) : F.Bound c (n*D) u := by
  induction h with
  | zero => exact Frame.Bound.zero _ hc (by positivity)
  | atom h => simpa using ha _ h
  | neg _ ih => exact ih.neg
  | add _ _ ih ih' => rw [Nat.cast_add,add_mul]; exact ih.add ih'
  | mono _ hn ih => exact ih.cost (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hD)

end Expansion

namespace Frame

variable (F : Frame H)
/-- A simultaneous expansion for the value and one partial derivative. -/
structure First (i : ℤ) (t : ℝ) (n : ℕ) (f : (ℤ → ℝ) → Gr ℝ) : Prop where
  cd : GCD 1 f
  value : Expansion (F.Core t) n (f F.v)
  deriv : Expansion (F.Hit t) n (gpd i f F.v)

namespace First
variable {F} {i : ℤ} {t t' : ℝ} {n m : ℕ} {f g : (ℤ → ℝ) → Gr ℝ}

theorem mono (h : F.First i t n f) (ht : t ≤ t') (hn : n ≤ m) : F.First i t' m f :=
  ⟨h.cd,(h.value.map fun _ e => e.mono ht).mono hn,(h.deriv.map fun _ e => e.mono ht).mono hn⟩

theorem sub (h : F.First i t n f) (k : F.First i t m g) :
    F.First i t (n+m) (fun v => f v - g v) := by
  refine ⟨h.cd.sub k.cd,h.value.sub k.value,?_⟩
  have he : gpd i (fun v => f v - g v) F.v = gpd i f F.v - gpd i g F.v := by
    ext J; exact Gr.pd_sub (h.cd J) (k.cd J) _ _
  rw [he]
  exact h.deriv.sub k.deriv

theorem mul (h : F.First i t n f) (k : F.First i t' m g) :
    F.First i (t+t') (2*(n*m)) (fun v => f v * g v) := by
  refine ⟨h.cd.mul k.cd,(h.value.mul k.value (fun _ _ a b => a.mul b)).mono (by omega),?_⟩
  rw [gpd_mul h.cd k.cd,two_mul]
  exact (h.deriv.mul k.value (fun _ _ a b => a.mul b)).add
    (h.value.mul k.deriv (fun _ _ a b => a.hit b))

theorem sum {α : Type*} {I : Finset α} {u : α → (ℤ → ℝ) → Gr ℝ} {k : α → ℕ}
    (h : ∀ a ∈ I, F.First i t (k a) (u a)) :
    F.First i t (∑ a ∈ I, k a) (fun v => ∑ a ∈ I, u a v) := by
  refine ⟨GCD.sum fun a ha => (h a ha).cd, Expansion.sum (fun a ha => (h a ha).value),?_⟩
  have he : gpd i (fun v => ∑ a ∈ I, u a v) F.v = ∑ a ∈ I, gpd i (u a) F.v := by
    ext J
    simp only [gpd_apply,Gr.sum_apply]
    exact pd_sum (fun a ha => (h a ha).cd J) _ _
  rw [he]
  exact Expansion.sum fun a ha => (h a ha).deriv

end First
end Frame
end Bost.An.Scalar
