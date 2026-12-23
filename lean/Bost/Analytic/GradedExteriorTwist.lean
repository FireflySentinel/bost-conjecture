module

public import Bost.Analytic.GradedKasparovCycle
public import Bost.Analytic.HilbertModuleComplete

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.Analytic

section Ring

variable {R : Type*} [Ring R] [Algebra ℂ R]

def gradingProjection (γ : R) : R := (1/2 : ℂ) • (1+γ)

theorem gradingProjection_square (γ : R) (h : γ*γ=1) :
    gradingProjection γ * gradingProjection γ = gradingProjection γ := by
  unfold gradingProjection
  rw [mul_smul_comm,smul_mul_assoc,smul_smul]
  simp only [add_mul,mul_add,one_mul,mul_one,h]
  rw [show (1/2:ℂ)*(1/2)=1/4 by norm_num]
  have he : (1: R)+γ+(γ+1) = (2:ℂ) • (1+γ) := by
    rw [two_smul]
    abel
  rw [he,smul_smul,show (1/4:ℂ)*2=1/2 by norm_num]

theorem gradingProjection_commutes (γ T : R) (h : γ*T=T*γ) :
    gradingProjection γ * T = T * gradingProjection γ := by
  unfold gradingProjection
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,h]

theorem gradingProjection_exchange (γ T : R) (h : γ*T=-(T*γ)) :
    T*gradingProjection γ = (1-gradingProjection γ)*T := by
  have hh : T*γ = -(γ*T) := by rw [h,neg_neg]
  unfold gradingProjection
  rw [mul_smul_comm,mul_add,mul_one,hh,sub_mul,one_mul,smul_mul_assoc,add_mul,one_mul,smul_add,smul_add,smul_neg]
  have ht : (1/2:ℂ) • T+(1/2:ℂ) • T = T := by
    rw [← add_smul,show (1/2:ℂ)+(1/2)=1 by norm_num,one_smul]
  calc
    _ = (1/2:ℂ) • T - (1/2:ℂ) • (γ*T) := by abel
    _ = T - ((1/2:ℂ) • T + (1/2:ℂ) • (γ*T)) := by
      rw [← sub_sub]
      congr 1
      exact (eq_sub_iff_add_eq.mpr ht)
    _ = _ := rfl

end Ring

section TwistHom

variable {A R : Type*} [NonUnitalRing A] [Module ℂ A]
  [StarRing A] [Ring R] [Algebra ℂ R] [StarRing R]
  (φ κφ : A →⋆ₙₐ[ℂ] R) (p : R) (hp : p*p=p) (hs : star p=p)
  (hc : ∀ a, p*φ a=φ a*p) (hk : ∀ a, p*κφ a=κφ a*p)

theorem swap_middle_mul {S : Type*} [Semigroup S] (a b c d : S) (h : b*c=c*b) :
    (a*b)*(c*d) = (a*c)*(b*d) := by
  calc
    _ = (a*(b*c))*d := by simp only [mul_assoc]
    _ = (a*(c*b))*d := by rw [h]
    _ = _ := by simp only [mul_assoc]

include hp hc hk in
theorem twistedRep_mul (a b : A) :
    p*φ (a*b)+(1-p)*κφ (a*b) =
      (p*φ a+(1-p)*κφ a)*(p*φ b+(1-p)*κφ b) := by
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have hq : (1-p)*(1-p)=1-p := by rw [mul_sub,mul_one,hqp,sub_zero]
  have hq' (a : A) : (1-p)*φ a=φ a*(1-p) := by rw [sub_mul,mul_sub,one_mul,mul_one,hc]
  have hqκ (a : A) : (1-p)*κφ a=κφ a*(1-p) := by rw [sub_mul,mul_sub,one_mul,mul_one,hk]
  rw [map_mul,map_mul]
  symm
  calc
    _ = (p*p)*(φ a*φ b) + (p*(1-p))*(φ a*κφ b) +
        ((1-p)*p)*(κφ a*φ b) + ((1-p)*(1-p))*(κφ a*κφ b) := by
      rw [add_mul,mul_add,mul_add,swap_middle_mul p (φ a) p (φ b) (hc a).symm,
        swap_middle_mul p (φ a) (1-p) (κφ b) (hq' a).symm,
        swap_middle_mul (1-p) (κφ a) p (φ b) (hk a).symm,
        swap_middle_mul (1-p) (κφ a) (1-p) (κφ b) (hqκ a).symm]
      abel
    _ = _ := by rw [hp,hpq,hqp,hq,zero_mul,zero_mul,add_zero,add_zero]

def twistedRepresentation : A →⋆ₙₐ[ℂ] R where
  toFun a := p*φ a+(1-p)*κφ a
  map_zero' := by rw [map_zero,map_zero,mul_zero,mul_zero,add_zero]
  map_add' a b := by rw [map_add,map_add,mul_add,mul_add]; abel
  map_mul' := twistedRep_mul φ κφ p hp hc hk
  map_smul' r a := by rw [map_smul,map_smul,mul_smul_comm,mul_smul_comm,smul_add]; rfl
  map_star' a := by
    have h₁ := hc (star a)
    have h₂ := hk (star a)
    rw [map_star] at h₁ h₂
    rw [map_star,map_star,star_add,star_mul,star_mul,star_sub,star_one,hs,h₁]
    rw [mul_sub,sub_mul,one_mul,mul_one,h₂]

end TwistHom

section Defect

variable {R : Type*} [Ring R] (p T a b : R)
  (hT : T*p=(1-p)*T)

include hT in
theorem graded_twisted_commutator :
    T*(p*a+(1-p)*b)-(p*b+(1-p)*a)*T =
      (1-p)*(T*a-a*T)+p*(T*b-b*T) := by
  have hT' : T*(1-p)=p*T := by rw [mul_sub,mul_one,hT,sub_mul,one_mul,sub_sub_cancel]
  simp only [mul_add,add_mul,← mul_assoc,hT,hT']
  simp only [mul_sub,sub_mul,one_mul,mul_assoc]
  abel

theorem twisted_defect (hT : T*p=p*T) :
    T*(p*a+(1-p)*b) = p*(T*a)+(1-p)*(T*b) := by
  have hT' : T*(1-p)=(1-p)*T := by rw [mul_sub,sub_mul,mul_one,one_mul,hT]
  rw [mul_add,←mul_assoc,←mul_assoc,hT,hT',mul_assoc,mul_assoc]

end Defect

end Bost.Analytic
