import Bost.Projection.Defect
import Bost.Ell1

/-! # The diagonal grading of a matrix algebra -/
noncomputable section
open scoped Classical Matrix.Norms.Operator
namespace Bost.Proj

variable {S : Type} [Fintype S] [DecidableEq S] {A : Type*} [NormedRing A]

def diag (f : S → Prop) (A : Type*) [NormedRing A] : Matrix S S A :=
  Matrix.diagonal fun i => if f i then 1 else 0

omit [Fintype S] in
theorem diag_apply (f : S → Prop) (i j : S) :
    diag f A i j = if i=j ∧ f i then 1 else 0 := by
  by_cases h : i=j <;> simp [diag,h]

theorem diag_left (f : S → Prop) (x : Matrix S S A) (i j : S) :
    (diag f A * x) i j = if f i then x i j else 0 := by
  rw [diag,Matrix.diagonal_mul,ite_mul,one_mul,zero_mul]

theorem diag_right (f : S → Prop) (x : Matrix S S A) (i j : S) :
    (x * diag f A) i j = if f j then x i j else 0 := by
  rw [diag,Matrix.mul_diagonal,mul_ite,mul_one,mul_zero]

theorem diag_le (f : S → Prop) (h1 : ‖(1:A)‖ ≤ 1) : ‖diag f A‖ ≤ 1 := by
  refine Ell1.matrix_norm_le zero_le_one fun i => ?_
  by_cases h : f i
  · simpa [diag_apply,h,apply_ite norm] using h1
  · simp [diag_apply,h]

theorem diag_idem (f : S → Prop) : diag f A * diag f A = diag f A := by
  apply Matrix.ext; intro i j
  rw [diag_left]
  by_cases h : f i <;> simp [diag_apply,h]

theorem diag_grade (c : Scale) (f : S → Prop) (h1 : ‖(1:A)‖ ≤ 1) :
    Grading c (diag (fun i => ¬ f i) A) (diag f A) := by
  refine ⟨Scale.Size.unit (diag_le _ h1),Scale.Size.unit (diag_le _ h1),diag_idem _,diag_idem _,
    ?_,?_,?_⟩
  · apply Matrix.ext; intro i j
    rw [diag_left]; by_cases h : f i <;> simp [h,diag_apply]
  · apply Matrix.ext; intro i j
    rw [diag_left]; by_cases h : f i <;> simp [h,diag_apply]
  · apply Matrix.ext; intro i j
    by_cases h : f i <;> simp [h,diag_apply,Matrix.one_apply]

theorem diag_switch {x : Matrix S S A} {f g : S → Prop}
    (h : ∀ i j, x i j ≠ 0 → (f i ↔ g j)) : diag f A * x = x * diag g A := by
  apply Matrix.ext; intro i j
  rw [diag_left,diag_right]
  by_cases hz : x i j = 0
  · simp [hz]
  · simp only [h i j hz]

theorem diag_graded {x y : Matrix S S A} {f : S → Prop}
    (hx : ∀ i j, x i j ≠ 0 → (f i ↔ f j))
    (hy : ∀ i j, y i j ≠ 0 → (f i ↔ ¬f j)) :
    Graded (diag (fun i => ¬ f i) A) (diag f A) x y :=
  ⟨diag_switch fun i j h => not_congr (hx i j h),diag_switch hx,
    diag_switch fun i j h => (not_congr (hy i j h)).trans not_not,diag_switch hy⟩

end Bost.Proj
