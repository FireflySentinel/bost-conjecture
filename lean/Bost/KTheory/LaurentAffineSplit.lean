module

public import Bost.KTheory.LaurentExactInverse

@[expose] public noncomputable section
open Filter Topology

namespace Bost.KTheory.Toeplitz

variable {A : Type*} [NormedRing A] [CompleteSpace A]


def affineLaurent (U V : A) : Laurent A :=
  Ell1.single 1 U + Ell1.single (Multiplicative.ofAdd (1:ℤ)) V

theorem continuous_affineLaurent : Continuous fun z : A×A => affineLaurent z.1 z.2 :=
  ((Ell1.continuous_single 1).comp continuous_fst).add
    ((Ell1.continuous_single (Multiplicative.ofAdd (1:ℤ))).comp continuous_snd)

theorem coeff_affine_mul (U V : A) (b : Laurent A) (k : ℤ) :
    coeff (affineLaurent U V*b) k=U*coeff b k+V*coeff b (k-1) := by
  rw [affineLaurent,add_mul]
  change ((Ell1.single (1 : Multiplicative ℤ) U : Laurent A)*b) (Multiplicative.ofAdd k) +
    (Ell1.single (Multiplicative.ofAdd (1:ℤ)) V*b) (Multiplicative.ofAdd k) = _
  rw [Ell1.single_mul_apply,Ell1.single_mul_apply,inv_one,one_mul]
  have h : (Multiplicative.ofAdd (1:ℤ))⁻¹*Multiplicative.ofAdd k = Multiplicative.ofAdd (k-1) := by
    change -1+k=k-1
    omega
  rw [h]
  rfl

theorem coeff_mul_affine (U V : A) (b : Laurent A) (k : ℤ) :
    coeff (b*affineLaurent U V) k=coeff b k*U+coeff b (k-1)*V := by
  rw [affineLaurent,mul_add]
  change (b*(Ell1.single (1 : Multiplicative ℤ) U : Laurent A)) (Multiplicative.ofAdd k) +
    (b*Ell1.single (Multiplicative.ofAdd (1:ℤ)) V) (Multiplicative.ofAdd k) = _
  rw [Ell1.mul_single_apply,Ell1.mul_single_apply,inv_one,mul_one]
  have h : Multiplicative.ofAdd k*(Multiplicative.ofAdd (1:ℤ))⁻¹ = Multiplicative.ofAdd (k-1) := by
    change k+(-1)=k-1
    omega
  rw [h]
  rfl

omit [CompleteSpace A] in
theorem coeff_affine_constant (a : A) (k : ℤ) : coeff (Ell1.single 1 a) k=if k=0 then a else 0 := by
  rw [coeff,Ell1.single_apply]
  rfl

theorem affine_inverse_coeff_left {U V : A} {b : Laurent A} (h : affineLaurent U V*b=1) (k : ℤ) :
    U*coeff b k+V*coeff b (k-1)=if k=0 then 1 else 0 := by
  have he := congrArg (fun a => coeff a k) h
  rw [coeff_affine_mul,show (1 : Laurent A)=Ell1.single 1 1 from Ell1.one_def,coeff_affine_constant] at he
  exact he

theorem affine_inverse_coeff_right {U V : A} {b : Laurent A} (h : b*affineLaurent U V=1) (k : ℤ) :
    coeff b k*U+coeff b (k-1)*V=if k=0 then 1 else 0 := by
  have he := congrArg (fun a => coeff a k) h
  rw [coeff_mul_affine,show (1 : Laurent A)=Ell1.single 1 1 from Ell1.one_def,coeff_affine_constant] at he
  exact he

theorem affine_coeff_commute {U V : A} (hUV : U+V=1) {b : Laurent A}
    (hL : affineLaurent U V*b=1) (hR : b*affineLaurent U V=1) (k : ℤ) :
    Commute U (coeff b k) ∧ Commute V (coeff b k) := by
  have hU : U=1-V := by rw [← hUV,add_sub_cancel_right]
  let a := affineLaurent U V
  let c : Laurent A := Ell1.single 1 V
  have hcomm : a*c=c*a := by
    change affineLaurent U V*Ell1.single 1 V=Ell1.single 1 V*affineLaurent U V
    unfold affineLaurent
    rw [add_mul,mul_add,Ell1.single_mul_single,Ell1.single_mul_single,Ell1.single_mul_single,Ell1.single_mul_single]
    simp only [mul_one,one_mul]
    have h : U*V=V*U := by rw [hU]; noncomm_ring
    rw [h]
  have hbcomm : c*b=b*c := calc
    _=(b*a)*c*b := by rw [show b*a=1 from hR,one_mul]
    _=b*(a*c)*b := by simp only [mul_assoc]
    _=b*(c*a)*b := by rw [hcomm]
    _=b*c*(a*b) := by simp only [mul_assoc]
    _=b*c := by rw [show a*b=1 from hL,mul_one]
  have he := congrArg (fun x : Laurent A => coeff x k) hbcomm
  change ((Ell1.single (1 : Multiplicative ℤ) V : Laurent A)*b) (Multiplicative.ofAdd k) = (b*(Ell1.single (1 : Multiplicative ℤ) V : Laurent A)) (Multiplicative.ofAdd k) at he
  rw [Ell1.single_mul_apply,Ell1.mul_single_apply,inv_one,one_mul,mul_one] at he
  have hv : Commute V (coeff b k) := he
  exact ⟨hU.symm ▸ (Commute.one_left (coeff b k)).sub_left hv,hv⟩

def negativeLaurent (b : Laurent A) : Laurent A :=
  Ell1.mk (fun k => if Multiplicative.toAdd k<0 then b k else 0)
    (b.summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      split_ifs <;> simp only [le_refl,norm_zero,norm_nonneg]))

def positiveLaurent (b : Laurent A) : Laurent A := b-negativeLaurent b

omit [CompleteSpace A] in
theorem coeff_negativeLaurent (b : Laurent A) (k : ℤ) :
    coeff (negativeLaurent b) k=if k<0 then coeff b k else 0 := rfl

theorem coeff_positiveLaurent (b : Laurent A) (k : ℤ) :
    coeff (positiveLaurent b) k=if k<0 then 0 else coeff b k := by
  change coeff b k-coeff (negativeLaurent b) k=_
  rw [coeff_negativeLaurent]
  split_ifs <;> simp

def affineProjection (V : A) (b : Laurent A) : A := V*coeff b (-1)

theorem affine_mul_negative {U V : A} {b : Laurent A} (h : affineLaurent U V*b=1) :
    affineLaurent U V*negativeLaurent b=Ell1.single 1 (affineProjection V b) := by
  apply Ell1.ext
  intro j
  let k := Multiplicative.toAdd j
  change coeff (affineLaurent U V*negativeLaurent b) k=coeff (Ell1.single 1 (affineProjection V b)) k
  rw [coeff_affine_mul,coeff_negativeLaurent,coeff_negativeLaurent,coeff_affine_constant]
  by_cases hk : k<0
  · rw [ite_eq_left hk,ite_eq_left (by omega : k-1<0),ite_eq_right (by omega : k≠0)]
    exact (affine_inverse_coeff_left h k).trans (ite_eq_right (by omega : k≠0))
  · by_cases hz : k=0
    · rw [hz]
      simp only [lt_self_iff_false,ite_false,mul_zero,zero_sub,neg_lt_zero,zero_add,ite_true]
      change V*coeff b (-1)=affineProjection V b
      rfl
    · rw [ite_eq_right hk,ite_eq_right (by omega : ¬k-1<0),mul_zero,mul_zero,add_zero,ite_eq_right hz]

theorem negative_mul_affine {U V : A} (hUV : U+V=1) {b : Laurent A}
    (hL : affineLaurent U V*b=1) (hR : b*affineLaurent U V=1) :
    negativeLaurent b*affineLaurent U V=Ell1.single 1 (affineProjection V b) := by
  have he : negativeLaurent b*affineLaurent U V=affineLaurent U V*negativeLaurent b := by
    apply Ell1.ext
    intro j
    let k := Multiplicative.toAdd j
    change coeff (negativeLaurent b*affineLaurent U V) k=coeff (affineLaurent U V*negativeLaurent b) k
    rw [coeff_mul_affine,coeff_affine_mul]
    have h₀ := (affine_coeff_commute hUV hL hR k).1
    have h₁ := (affine_coeff_commute hUV hL hR (k-1)).2
    simp only [coeff_negativeLaurent]
    split_ifs <;> simp [h₀.eq,h₁.eq]
  exact he.trans (affine_mul_negative hL)

theorem affine_mul_positive {U V : A} {b : Laurent A} (h : affineLaurent U V*b=1) :
    affineLaurent U V*positiveLaurent b=Ell1.single 1 (1-affineProjection V b) := by
  rw [positiveLaurent,mul_sub,h,affine_mul_negative h,Ell1.single_sub,← Ell1.one_def]

theorem positive_mul_affine {U V : A} (hUV : U+V=1) {b : Laurent A}
    (hL : affineLaurent U V*b=1) (hR : b*affineLaurent U V=1) :
    positiveLaurent b*affineLaurent U V=Ell1.single 1 (1-affineProjection V b) := by
  rw [positiveLaurent,sub_mul,hR,negative_mul_affine hUV hL hR,Ell1.single_sub,← Ell1.one_def]

end Bost.KTheory.Toeplitz
