module

public import Bost.KTheory.LaurentAffineSplit

@[expose] public noncomputable section

namespace Bost.KTheory.Toeplitz

variable {A : Type*} [NormedRing A] [CompleteSpace A]


omit [CompleteSpace A] in
theorem coeff_mul_constant (b : Laurent A) (a : A) (k : ℤ) :
    coeff (b*Ell1.single 1 a) k=coeff b k*a := by
  change (b*(Ell1.single (1 : Multiplicative ℤ) a : Laurent A)) (Multiplicative.ofAdd k)=_
  rw [Ell1.mul_single_apply,inv_one,mul_one]
  rfl

omit [CompleteSpace A] in
theorem coeff_constant_mul (b : Laurent A) (a : A) (k : ℤ) :
    coeff (Ell1.single 1 a*b) k=a*coeff b k := by
  change ((Ell1.single (1 : Multiplicative ℤ) a : Laurent A)*b) (Multiplicative.ofAdd k)=_
  rw [Ell1.single_mul_apply,inv_one,one_mul]
  rfl

structure AffineSplitSpec (U V : A) (b : Laurent A) : Prop where
  idem : affineProjection V b*affineProjection V b=affineProjection V b
  zeroTerm : U*coeff b 0=1-affineProjection V b
  negative : ∀ k : ℤ, k<0 →
    affineProjection V b*coeff b k=coeff b k ∧ coeff b k*affineProjection V b=coeff b k ∧
    (1-affineProjection V b)*coeff b k=0 ∧ coeff b k*(1-affineProjection V b)=0
  nonnegative : ∀ k : ℤ, 0≤k →
    affineProjection V b*coeff b k=0 ∧ coeff b k*affineProjection V b=0 ∧
    (1-affineProjection V b)*coeff b k=coeff b k ∧ coeff b k*(1-affineProjection V b)=coeff b k

theorem affineSplit {U V : A} (hUV : U+V=1) {b : Laurent A}
    (hL : affineLaurent U V*b=1) (hR : b*affineLaurent U V=1) : AffineSplitSpec U V b := by
  let a := affineLaurent U V
  let n := negativeLaurent b
  let s := positiveLaurent b
  let p := affineProjection V b
  let q := 1-p
  let P : Laurent A := Ell1.single 1 p
  let Q : Laurent A := Ell1.single 1 q
  have hn : a*n=P := affine_mul_negative hL
  have hnr : n*a=P := negative_mul_affine hUV hL hR
  have hs : a*s=Q := affine_mul_positive hL
  have hsr : s*a=Q := positive_mul_affine hUV hL hR
  have he₁ : n*Q=P*s := by rw [← hs,← mul_assoc,hnr]
  have he₂ : Q*n=s*P := by rw [← hsr,mul_assoc,hn]
  have hnq : n*Q=0 := by
    apply Ell1.ext
    intro j
    let k := Multiplicative.toAdd j
    change coeff (n*Q) k=0
    by_cases hk : k<0
    · rw [he₁]
      change coeff (Ell1.single 1 p*positiveLaurent b) k=0
      rw [coeff_constant_mul,coeff_positiveLaurent,ite_eq_left hk,mul_zero]
    · change coeff (negativeLaurent b*Ell1.single 1 q) k=0
      rw [coeff_mul_constant,coeff_negativeLaurent,ite_eq_right hk,zero_mul]
  have hps : P*s=0 := he₁.symm.trans hnq
  have hqn : Q*n=0 := by
    apply Ell1.ext
    intro j
    let k := Multiplicative.toAdd j
    change coeff (Q*n) k=0
    by_cases hk : k<0
    · rw [he₂]
      change coeff (positiveLaurent b*Ell1.single 1 p) k=0
      rw [coeff_mul_constant,coeff_positiveLaurent,ite_eq_left hk,zero_mul]
    · change coeff (Ell1.single 1 q*negativeLaurent b) k=0
      rw [coeff_constant_mul,coeff_negativeLaurent,ite_eq_right hk,mul_zero]
  have hsp : s*P=0 := he₂.symm.trans hqn
  have hpq : p*q=0 := by
    have h : P*Q=0 := by rw [← hn,mul_assoc,hnq,mul_zero]
    have he : (Ell1.single (1:Multiplicative ℤ) (p*q) : Laurent A)=0 := by
      calc
        _ = P*Q := by dsimp [P,Q]; rw [Ell1.single_mul_single,mul_one]
        _ = 0 := h
    exact Ell1.single_injective (R:=A) (1:Multiplicative ℤ) (he.trans (Ell1.single_zero (1:Multiplicative ℤ)).symm)
  have hp : p*p=p := by
    change p*(1-p)=0 at hpq
    rwa [mul_sub,mul_one,sub_eq_zero,eq_comm] at hpq
  have hzero : U*coeff b 0=q := by
    have h := affine_inverse_coeff_left hL 0
    simp only [zero_sub,ite_true] at h
    exact eq_sub_of_add_eq h
  refine ⟨hp,hzero,?_,?_⟩
  · intro k hk
    have hq₁ := congrArg (fun x => coeff x k) hqn
    change coeff (Ell1.single 1 q*negativeLaurent b) k=coeff 0 k at hq₁
    rw [coeff_constant_mul,coeff_negativeLaurent,ite_eq_left hk] at hq₁
    change q*coeff b k=0 at hq₁
    have hq₂ := congrArg (fun x => coeff x k) hnq
    change coeff (negativeLaurent b*Ell1.single 1 q) k=coeff 0 k at hq₂
    rw [coeff_mul_constant,coeff_negativeLaurent,ite_eq_left hk] at hq₂
    change coeff b k*q=0 at hq₂
    refine ⟨?_,?_,hq₁,hq₂⟩
    · change (1-p)*coeff b k=0 at hq₁
      rwa [sub_mul,one_mul,sub_eq_zero,eq_comm] at hq₁
    · change coeff b k*(1-p)=0 at hq₂
      rwa [mul_sub,mul_one,sub_eq_zero,eq_comm] at hq₂
  · intro k hk
    have hk' : ¬k<0 := not_lt.mpr hk
    have hp₁ := congrArg (fun x => coeff x k) hps
    change coeff (Ell1.single 1 p*positiveLaurent b) k=coeff 0 k at hp₁
    rw [coeff_constant_mul,coeff_positiveLaurent,ite_eq_right hk'] at hp₁
    change p*coeff b k=0 at hp₁
    have hp₂ := congrArg (fun x => coeff x k) hsp
    change coeff (positiveLaurent b*Ell1.single 1 p) k=coeff 0 k at hp₂
    rw [coeff_mul_constant,coeff_positiveLaurent,ite_eq_right hk'] at hp₂
    change coeff b k*p=0 at hp₂
    exact ⟨hp₁,hp₂,by change (1-p)*coeff b k=coeff b k; rw [sub_mul,one_mul,hp₁,sub_zero],
      by change coeff b k*(1-p)=coeff b k; rw [mul_sub,mul_one,hp₂,sub_zero]⟩

end Bost.KTheory.Toeplitz
