import Bost.An.Conn.Uniform

/-! # Cut and time derivatives of functions on the space of paths -/
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn.Var

abbrev Axis := Option ℤ
abbrev Path := ℤ → ℝ
abbrev Field := Path → ℝ → ℝ

def V : Axis → Path → ℝ → Path
  | none,v,_ => v
  | some i,v,t => Function.update v i t

def U : Axis → ℝ → ℝ → ℝ
  | none,_,t => t
  | some _,u,_ => u

def base : Axis → Path → ℝ → ℝ
  | none,_,u => u
  | some i,v,_ => v i

def slope : Axis → ℤ → ℝ
  | none,_ => 1
  | some i,j => if j = i then -1 else 0

@[simp] theorem V_base (a : Axis) (v : Path) (u : ℝ) : V a v (base a v u) = v := by
  cases a <;> simp [V,base]

@[simp] theorem U_base (a : Axis) (v : Path) (u : ℝ) : U a u (base a v u) = u := by
  cases a <;> rfl

theorem V_smooth (a : Axis) (v : Path) (i : ℤ) : ContDiff ℝ ∞ fun t => V a v t i := by
  cases a with
  | none => exact contDiff_const
  | some j =>
    by_cases h : i = j
    · subst j; simp [V]; exact contDiff_id
    · simp only [V,Function.update_of_ne h]; exact contDiff_const

theorem U_smooth (a : Axis) (u : ℝ) : ContDiff ℝ ∞ (U a u) := by
  cases a
  · exact contDiff_id
  · exact contDiff_const

theorem slope_deriv (a : Axis) (v : Path) (u : ℝ) (i : ℤ) (t : ℝ) :
    HasDerivAt (fun z => U a u z - V a v z i) (slope a i) t := by
  cases a with
  | none => exact (hasDerivAt_id' t).sub_const _
  | some j =>
    by_cases h : i = j
    · subst j; simp only [V,U,slope,Function.update_self,ite_true]; exact (hasDerivAt_id' t).const_sub _
    · simp only [V,U,slope,Function.update_of_ne h,ite_false,h]; exact hasDerivAt_const _ _

def D (a : Axis) (g : Field) (v : Path) (u : ℝ) : ℝ :=
  deriv (fun t => g (V a v t) (U a u t)) (base a v u)

def jet : List Axis → Field → Field
  | [], g => g
  | a::l, g => D a (jet l g)

def Has (a : Axis) (g : Field) (v : Path) (u y : ℝ) :=
  HasDerivAt (fun t => g (V a v t) (U a u t)) y (base a v u)

theorem Has.eq {a : Axis} {g : Field} {v : Path} {u y : ℝ} (h : Has a g v u y) : D a g v u = y :=
  HasDerivAt.deriv h

theorem Has.mul {a : Axis} {g f : Field} {v : Path} {u y z : ℝ} (h : Has a g v u y)
    (k : Has a f v u z) : Has a (fun v u => g v u * f v u) v u (y * f v u + g v u * z) := by
  unfold Has at *
  have hh := h.mul k
  simp only [V_base,U_base] at hh
  exact hh

theorem Has.sum {ι : Type*} {a : Axis} {f : ι → Field} {v : Path} {u : ℝ} {y : ι → ℝ}
    {S : Finset ι} (h : ∀ i ∈ S, Has a (f i) v u (y i)) :
    Has a (fun v u => ∑ i ∈ S, f i v u) v u (∑ i ∈ S, y i) :=
  HasDerivAt.fun_sum h

def coeff (E : ℝ → ℝ) (l : List Axis) (i : ℤ) (v : Path) (u : ℝ) :=
  - (l.map (fun a => slope a i)).prod * iteratedDeriv l.length E (u-v i)

theorem coeff_deriv {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) (l : List Axis)
    (a : Axis) (v : Path) (u : ℝ) (i : ℤ) :
    Has a (coeff E l i) v u (coeff E (a::l) i v u) := by
  have hc : Differentiable ℝ (iteratedDeriv l.length E) :=
    hE.differentiable_iteratedDeriv l.length (by exact_mod_cast ENat.natCast_lt_top l.length)
  have h := ((hc _).hasDerivAt.comp (base a v u) (slope_deriv a v u i _)).const_mul
    (-(l.map (fun a => slope a i)).prod)
  refine h.congr_deriv ?_
  simp only [coeff,V_base,U_base,List.map_cons,List.prod_cons,List.length_cons,iteratedDeriv_succ]
  ring

end Bost.An.Cn.Var
