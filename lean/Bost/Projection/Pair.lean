import Bost.Projection.Bounds

/-! # Right-multiplied relations, and perturbing the pair -/
noncomputable section
namespace Bost.Proj
open scoped unitInterval
variable {A : Type*} [NormedRing A] {c : Scale} {x y u v : A}

structure Compressed (c : Scale) (x y : A) : Prop where
  sx : c.Size 1 x
  sy : c.Size 1 y
  comm : c.Err 12 (x*(y*(x*x))) (y*(x*(x*x)))
  sq : c.Err 12 (y*(y*(x*x))) (x*(x*(x*x)) - x*(x*(x*(x*x))))

structure Pair (c : Scale) (x y : A) : Prop where
  sx : c.Size 2 x
  sy : c.Size 2 y
  comm : c.Err 16 (x*(y*(x*x))) (y*(x*(x*x)))
  sq : c.Err 16 (y*(y*(x*x))) (x*(x*(x*x)) - x*(x*(x*(x*x))))

theorem Compressed.pair (h : Compressed c x y) : Pair c x y :=
  ⟨h.sx.mono (by decide), h.sy.mono (by decide), h.comm.mono (by decide), h.sq.mono (by decide)⟩

theorem Compressed.perturb (h : Compressed c x y) (hu : c.Err 1 u x) (hv : c.Err 1 v y) :
    Pair c u v := by
  have su : c.Size 2 u := hu.size h.sx
  have sv : c.Size 2 v := hv.size h.sy
  have huu := hu.mul hu su h.sx
  have h₃ := hu.mul huu su (h.sx.mul h.sx)
  have h₄ := hu.mul h₃ su (h.sx.mul (h.sx.mul h.sx))
  have h₅ := hu.mul h₄ su (h.sx.mul (h.sx.mul (h.sx.mul h.sx)))
  have hvuu := hv.mul huu sv (h.sx.mul h.sx)
  have h₆ := hu.mul hvuu su (h.sy.mul (h.sx.mul h.sx))
  have h₇ := hv.mul h₃ sv (h.sx.mul (h.sx.mul h.sx))
  have h₈ := hv.mul hvuu sv (h.sy.mul (h.sx.mul h.sx))
  exact ⟨su,sv,((h₆.trans h.comm).trans h₇.symm).mono (by decide),
    ((h₈.trans h.sq).trans (h₄.sub h₅).symm).mono (by decide)⟩

section
variable [NormedAlgebra ℝ A]

def line (x y : A) (s : I) := x + (s:ℝ) • (y-x)

@[simp] theorem line_zero (x y : A) : line x y 0 = x := by simp [line]
@[simp] theorem line_one (x y : A) : line x y 1 = y := by simp [line]

theorem line_error {n : ℕ} (h : c.Err n x y) (s : I) : c.Err n (line x y s) x := by
  rw [Scale.Err,line,add_sub_cancel_left,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_of_nonneg s.2.1]; exact s.2.2)).trans
    h.symm.le

theorem Compressed.interpolate (h : Compressed c x y) (hu : c.Err 1 x u) (hv : c.Err 1 y v)
    (s : I) : Pair c (line x u s) (line y v s) :=
  h.perturb (line_error hu s) (line_error hv s)

end
end Bost.Proj
