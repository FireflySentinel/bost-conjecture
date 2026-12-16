import Bost.Projection.Start

/-! # Three straight segments from the input to the flat polynomial -/
noncomputable section
open scoped unitInterval
namespace Bost.Proj

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {c : Scale} {e f x y j q u v a b : A}
  {k m n : ℕ}

@[simp] theorem line_self (u : A) (s : I) : line u u s = u := by simp [line]

theorem mul_line (x u v : A) (s : I) : x * line u v s = line (x*u) (x*v) s := by
  rw [line,line,mul_add,mul_smul_comm,mul_sub]

theorem line_mul (x u v : A) (s : I) : line u v s * x = line (u*x) (v*x) s := by
  rw [line,line,add_mul,smul_mul_assoc,sub_mul]

theorem norm_time (s : I) : ‖(s:ℝ)‖ ≤ 1 := by rw [Real.norm_of_nonneg s.2.1]; exact s.2.2

theorem size_line (hu : c.Size m u) (hv : c.Size n v) (s : I) :
    c.Size (max m (max n m+1)+1) (line u v s) :=
  hu.add ((hv.sub hu).smul (norm_time s))

theorem err_line (hu : c.Err m u a) (hv : c.Err n v b) (s : I) :
    c.Err (max m (max n m+1)+1) (line u v s) (line a b s) :=
  hu.add ((hv.sub hu).smul (norm_time s))

omit [NormedAlgebra ℝ A] in
theorem with_reference (hea : u*f=0) (heb : f*v=0) (hff : f*f=f) :
    (u+f)*(v+f) = u*v+f := by
  rw [add_mul,mul_add,mul_add,hea,heb,hff,add_zero,zero_add]

namespace Start

variable (h : Start c e f x y j q)
include h

theorem first (s : I) : Good c (line (q+f) (j*q+f) s) := by
  refine ⟨(size_line (h.sq.add h.g.sf) (h.sa.add h.g.sf) s).mono (by decide),?_⟩
  rw [line_mul,mul_line,mul_line]
  rw [with_reference h.qf h.fq h.g.ff,with_reference h.qf h.fa h.g.ff,
    with_reference h.af h.fq h.g.ff,with_reference h.af h.fa h.g.ff,h.qq,h.qa,h.aq,h.aa,
    line_self,line_self]
  exact Scale.Err.refl _ _ _

theorem second (s : I) : Good c (line (j*q+f) (j*q*x+f) s) := by
  refine ⟨(size_line (h.sa.add h.g.sf) (h.sb.add h.g.sf) s).mono (by decide),?_⟩
  rw [line_mul,mul_line,mul_line,
    with_reference h.af h.fa h.g.ff,with_reference h.af h.fb h.g.ff,
    with_reference h.bf h.fa h.g.ff,with_reference h.bf h.fb h.g.ff,h.aa,h.ab]
  have he := err_line (h.ba.add_right f) (h.bb.add_right f) s
  have hh := err_line (Scale.Err.refl c 0 (line (j*q+f) (j*q*x+f) s)) he s
  rw [line_self] at hh
  exact hh.mono (by decide)

theorem third (hp : Pair c x y) (h1 : ‖(1:A)‖ ≤ 1) (s : I) :
    Good c (line (j*q*x+f) (polynomial e f x y) s) :=
  near_idem (hp.norm_poly h1 h.g) (hp.defect_poly h1 h.g h.graded)
    (((line_error h.reaches s).trans h.reaches).mono (by decide))

end Start
end Bost.Proj
