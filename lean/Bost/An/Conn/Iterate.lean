module

public import Bost.An.Conn.Chain

@[expose] public section

open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn.Var
variable {H : Type*} [Group H] {b : ℤ → H} {T : Finset ℤ} {E : ℝ → ℝ}
  {F : (H →₀ ℝ) → ℝ}

abbrev Blocks := List (List Axis)

def term (E : ℝ → ℝ) (b : ℤ → H) (T : Finset ℤ) : Blocks → ((H →₀ ℝ) → ℝ) → Field
  | [], F, v, u => F (avg E v b u)
  | l::ls, F, v, u => ∑ i ∈ T, coeff E l i v u * term E b T ls (Dd (jmp b i) F) v u

def insertD (a : Axis) : Blocks → List Blocks
  | [] => [[[a]]]
  | l::ls => ((a::l)::ls) :: (insertD a ls).map (l::·)

def expand : List Axis → List Blocks
  | [] => [[]]
  | a::l => (expand l).flatMap (insertD a)

theorem Has.add {a : Axis} {g f : Field} {v : Path} {u y z : ℝ} (h : Has a g v u y)
    (k : Has a f v u z) : Has a (fun v u => g v u + f v u) v u (y + z) :=
  HasDerivAt.add h k

theorem Has.list {ι : Type*} {a : Axis} {f : ι → Field} {v : Path} {u : ℝ} {y : ι → ℝ}
    (l : List ι) (h : ∀ i, Has a (f i) v u (y i)) :
    Has a (fun v u => (l.map fun i => f i v u).sum) v u (l.map y).sum := by
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i).add ih

omit [Group H] in
theorem term_deriv (hF : Sm F) (hb : Tame b) (hE : ContDiff ℝ ∞ E)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (a : Axis) (v : Path) (u : ℝ) (l : Blocks) :
    Has a (term E b T l F) v u ((insertD a l).map fun m => term E b T m F v u).sum := by
  induction l generalizing F with
  | nil =>
    simp only [insertD,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact eval_deriv hF hb hE hT a v u
  | cons l ls ih =>
    have hi (i : ℤ) := (coeff_deriv hE l a v u i).mul (ih (hF.Dd (jmp b i)))
    have hh := Has.sum (S := T)
      (f := fun i v u => coeff E l i v u * term E b T ls (Dd (jmp b i) F) v u)
      (fun i _ => hi i)
    refine HasDerivAt.congr_deriv hh ?_
    simp only [insertD,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
      Finset.sum_add_distrib,term]
    congr 1
    generalize insertD a ls = ms
    induction ms with
    | nil => simp
    | cons m ms ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ih]

omit [Group H] in
theorem jet_eq (hF : Sm F) (hb : Tame b) (hE : ContDiff ℝ ∞ E)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (l : List Axis) :
    jet l (fun v u => F (avg E v b u)) =
      fun v u => ((expand l).map fun m => term E b T m F v u).sum := by
  induction l with
  | nil => simp [jet,expand,term]
  | cons a l ih =>
    rw [jet,ih]
    funext v u
    have hd := Has.list (expand l) (f := fun m => term E b T m F)
      (term_deriv hF hb hE hT a v u)
    rw [hd.eq,expand]
    generalize expand l = ms
    induction ms with
    | nil => simp
    | cons m ms ih => simp only [List.map_cons,List.sum_cons,List.flatMap_cons,
        List.map_append,List.sum_append,ih]

end Bost.An.Cn.Var
