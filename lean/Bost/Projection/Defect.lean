import Bost.Projection.Grading

/-! # Norm and defect of the polynomial -/
noncomputable section
namespace Bost.Proj

variable {A : Type*} [NormedRing A] {c : Scale} {x y e f a b w : A} {m n : ℕ}

theorem upper_row (h : c.Err m (b*w) (a-a*a)) (k : c.Err n (a*b) (b*a)) :
    c.Err (max m n+1) (a*(a+b)+b*(w+(1-a))) (a+b) := by
  rw [Scale.Err,show a*(a+b)+b*(w+(1-a))-(a+b) = (b*w+a*b)-(a-a*a+b*a) by noncomm_ring]
  exact (h.add k).le

theorem lower_row (h : c.Err m (w*b) (a-a*a)) (k : c.Err n (w*a) (a*w)) :
    c.Err (max m n+1) (w*(a+b)+(1-a)*(w+(1-a))) (w+(1-a)) := by
  rw [Scale.Err,show w*(a+b)+(1-a)*(w+(1-a))-(w+(1-a)) = (w*b+w*a)-(a-a*a+a*w)
    by noncomm_ring]
  exact (h.add k).le

structure Good (c : Scale) (a : A) : Prop where
  size : c.Size 20 a
  defect : c.Err 80 (a*a) a

theorem Good.norm (h : Good c a) : ‖a‖ ≤ c.X^20 := h.size.le
theorem Good.bound (h : Good c a) : ‖a*a-a‖ ≤ ((c.X^20)^20)⁻¹ :=
  h.defect.le.trans (c.order (by decide))

theorem Pair.norm_poly (h : Pair c x y) (h1 : ‖(1:A)‖ ≤ 1) (g : Grading c e f) :
    c.Size 19 (polynomial e f x y) :=
  (g.se.mul (h.sixth.add (h.size_upper h1))).add
    (g.sf.mul ((h.sy.mul (h.sx.mul h.sx)).add ((Scale.Size.unit h1).sub h.sixth)))

theorem Pair.defect_poly (h : Pair c x y) (h1 : ‖(1:A)‖ ≤ 1) (g : Grading c e f)
    (q : Graded e f x y) :
    c.Err 44 (polynomial e f x y * polynomial e f x y) (polynomial e f x y) := by
  rw [square g q]
  exact ((upper_row (h.upper_lower h1) (h.comm_upper h1)).lmul g.se).add
    ((lower_row (h.lower_upper h1) h.comm_six.symm).lmul g.sf)

theorem Pair.good (h : Pair c x y) (h1 : ‖(1:A)‖ ≤ 1) (g : Grading c e f)
    (q : Graded e f x y) : Good c (polynomial e f x y) :=
  ⟨(h.norm_poly h1 g).mono (by decide),(h.defect_poly h1 g q).mono (by decide)⟩

theorem near_idem (ha : c.Size 19 a) (he : c.Err 44 (a*a) a) (h : c.Err 16 b a) :
    Good c b := by
  have hb : c.Size 20 b := h.size ha
  exact ⟨hb.mono (by decide),(((h.mul h hb ha).trans he).trans h.symm).mono (by decide)⟩

end Bost.Proj
