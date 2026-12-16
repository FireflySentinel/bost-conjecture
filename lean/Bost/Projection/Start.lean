import Bost.Projection.Defect

/-! # The initial corner and the constant rows -/
noncomputable section
namespace Bost.Proj

variable {A : Type*} [NormedRing A] {c : Scale} {e f x y j q : A}

structure Start (c : Scale) (e f x y j q : A) : Prop where
  g : Grading c e f
  graded : Graded e f x y
  sx : c.Size 1 x
  sj : c.Size 0 j
  sq : c.Size 1 q
  qq : q*q=q
  qj : q*j=q
  jx : j*x=x
  fq : f*q=0
  qf : q*f=0
  fj : f*j=0
  yx : y*x=0
  xj : c.Err 0 (x*j) (j*q)

namespace Start

variable (h : Start c e f x y j q)
include h

theorem fx : f*x=0 := by
  calc
    _ = f*(j*x) := congrArg (f * ·) h.jx.symm
    _ = 0 := by rw [← mul_assoc,h.fj,zero_mul]

theorem xf : x*f=0 := h.graded.fx.eq.symm.trans h.fx

theorem fx6 : f*x^6=0 := by rw [pow_succ',← mul_assoc,h.fx,zero_mul]

theorem ex6 : e*x^6=x^6 := by
  have hh := congrArg (· * x^6) h.g.total
  rwa [add_mul,h.fx6,add_zero,one_mul] at hh

theorem start_poly : polynomial e f x y = x^6+f := by
  rw [polynomial,upper,← mul_assoc y,h.yx,zero_mul,mul_zero,add_zero,zero_add,h.ex6,mul_sub,mul_one,h.fx6,sub_zero]

theorem sa : c.Size 1 (j*q) := h.sj.mul h.sq
theorem sb : c.Size 2 (j*q*x) := h.sa.mul h.sx
theorem aq : j*q*q=j*q := by rw [mul_assoc,h.qq]
theorem qa : q*(j*q)=q := by rw [← mul_assoc,h.qj,h.qq]
theorem aa : j*q*(j*q)=j*q := by rw [mul_assoc j q (j*q),h.qa]
theorem fa : f*(j*q)=0 := by rw [← mul_assoc,h.fj,zero_mul]
theorem af : j*q*f=0 := by rw [mul_assoc,h.qf,mul_zero]
theorem fb : f*(j*q*x)=0 := by rw [← mul_assoc,h.fa,zero_mul]
theorem bf : j*q*x*f=0 := by rw [mul_assoc,h.xf,mul_zero]
theorem ab : j*q*(j*q*x)=j*q*x := by rw [← mul_assoc,h.aa]

theorem xa : c.Err 1 (x*(j*q)) (j*q) := by
  have hh := h.xj.rmul h.sq
  rwa [mul_assoc x j,h.aq] at hh

theorem ba : c.Err 2 (j*q*x*(j*q)) (j*q) := by
  have hh := h.xa.lmul h.sa
  rwa [← mul_assoc _ x,h.aa] at hh

theorem bb : c.Err 3 (j*q*x*(j*q*x)) (j*q*x) := by
  have hh := h.ba.rmul h.sx
  rwa [mul_assoc (j*q*x)] at hh

theorem x2 : c.Err 1 (x^2) (j*q*x) := by
  have hh := h.xj.rmul h.sx
  rwa [mul_assoc x j,h.jx,← pow_two] at hh

theorem x4 : c.Err 5 (x^4) (j*q*x) := by
  rw [show x^4=x^2*x^2 by noncomm_ring]
  exact (h.x2.mul h.x2 (h.sx.pow (by decide : 0 < 2)) h.sb).trans h.bb

theorem x6 : c.Err 9 (x^6) (j*q*x) := by
  rw [show x^6=x^4*x^2 by noncomm_ring]
  exact (h.x4.mul h.x2 (h.sx.pow (by decide : 0 < 4)) h.sb).trans h.bb

theorem reaches : c.Err 9 (j*q*x+f) (polynomial e f x y) := by
  rw [h.start_poly]
  exact h.x6.symm.add_right _

end Start
end Bost.Proj
