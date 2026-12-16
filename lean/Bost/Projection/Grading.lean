import Bost.Projection.Polynomial

/-! # The even and odd summands of a graded pair -/
noncomputable section
namespace Bost.Proj
variable {A : Type*} [NormedRing A] {c : Scale} {e f x y : A}

structure Grading (c : Scale) (e f : A) : Prop where
  se : c.Size 0 e
  sf : c.Size 0 f
  ee : e*e = e
  ff : f*f = f
  ef : e*f = 0
  fe : f*e = 0
  total : e+f=1

structure Graded (e f x y : A) : Prop where
  ex : Commute e x
  fx : Commute f x
  ey : e*y = y*f
  fy : f*y = y*e

theorem Graded.interpolate [NormedAlgebra ℝ A] {x' y' : A} (h : Graded e f x y)
    (g : Graded e f x' y') (s : unitInterval) : Graded e f (line x x' s) (line y y' s) := by
  constructor <;> simp only [Commute,SemiconjBy,Proj.line,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    mul_sub,sub_mul,h.ex.eq,h.fx.eq,h.ey,h.fy,g.ex.eq,g.fx.eq,g.ey,g.fy]

theorem commute_geom (h : Commute e x) : Commute e (geom x) :=
  (((((Commute.one_right e).add_right h).add_right (h.pow_right 2)).add_right
    (h.pow_right 3)).add_right (h.pow_right 4)).add_right (h.pow_right 5)

theorem Graded.lower_e (h : Graded e f x y) : (y*(x*x))*e = f*(y*(x*x)) := by
  rw [mul_assoc,← (h.ex.mul_right h.ex).eq,← mul_assoc,← h.fy,mul_assoc]

theorem Graded.lower_f (h : Graded e f x y) : (y*(x*x))*f = e*(y*(x*x)) := by
  rw [mul_assoc,← (h.fx.mul_right h.fx).eq,← mul_assoc,← h.ey,mul_assoc]

theorem Graded.upper_e (h : Graded e f x y) : upper x y * e = f * upper x y := by
  rw [upper,mul_assoc,h.lower_e,← mul_assoc,← (commute_geom h.fx).eq,mul_assoc]

theorem Graded.upper_f (h : Graded e f x y) : upper x y * f = e * upper x y := by
  rw [upper,mul_assoc,h.lower_f,← mul_assoc,← (commute_geom h.ex).eq,mul_assoc]

theorem graded_row {a b : A} (hee : e*e=e) (hef : e*f=0)
    (ha : a*e=e*a) (ha' : a*f=f*a) (hb : b*e=f*b) (hb' : b*f=e*b)
    (u v : A) :
    e*(a+b)*(e*u+f*v) = e*(a*u+b*v) := by
  have he : e*(a+b)*e = e*a := by
    rw [mul_assoc,add_mul,ha,hb,mul_add,← mul_assoc,← mul_assoc,hee,hef,zero_mul,add_zero]
  have hf : e*(a+b)*f = e*b := by
    rw [mul_assoc,add_mul,ha',hb',mul_add,← mul_assoc,← mul_assoc,hee,hef,zero_mul,zero_add]
  rw [mul_add,← mul_assoc _ e,he,← mul_assoc _ f,hf,mul_assoc,mul_assoc,mul_add e]

def polynomial (e f x y : A) := e * (x^6 + upper x y) + f * (y*(x*x) + (1-x^6))

theorem square (g : Grading c e f) (h : Graded e f x y) :
    polynomial e f x y * polynomial e f x y =
      e * (x^6 * (x^6+upper x y) + upper x y * (y*(x*x)+(1-x^6))) +
      f * (y*(x*x) * (x^6+upper x y) + (1-x^6) * (y*(x*x)+(1-x^6))) := by
  have he := (h.ex.pow_right 6).eq.symm
  have hf := (h.fx.pow_right 6).eq.symm
  have he' : (1-x^6)*e=e*(1-x^6) := by rw [sub_mul,one_mul,he,mul_sub,mul_one]
  have hf' : (1-x^6)*f=f*(1-x^6) := by rw [sub_mul,one_mul,hf,mul_sub,mul_one]
  rw [polynomial,add_mul,graded_row g.ee g.ef he hf h.upper_e h.upper_f]
  congr 1
  exact (congrArg₂ (· * ·) (congrArg (f * ·) (add_comm _ _)) (add_comm _ _)).trans
    ((graded_row g.ff g.fe hf' he' h.lower_f h.lower_e _ _).trans (congrArg (f * ·) (add_comm _ _)))

end Bost.Proj
