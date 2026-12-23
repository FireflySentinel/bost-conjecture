module

public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace Bost.Lafforgue

section Ring

variable {R : Type*} [Ring R] (d j : R) (hd : d*d=0)

def normalizedContractionOperator := d+j*d*j

def contractionDefect := 1-d*j-j*d

include hd in
theorem normalizedContraction_square_defect : normalizedContractionOperator d j*normalizedContractionOperator d j-1 =
    -contractionDefect d j-contractionDefect d j*(d*j)-(j*d)*contractionDefect d j+
      j*(contractionDefect d j*(d*j)-(d*j)*contractionDefect d j)*j := by
  let p := d*j
  let q := j*d
  let r := contractionDefect d j
  have hr : r=1-p-q := rfl
  have hdd : j*d*d=0 := by rw [mul_assoc,hd,mul_zero]
  have h₁ : d*j*d=d-r*d := by
    rw [hr,sub_mul,sub_mul,one_mul]
    change d*j*d=d-(d-d*j*d-j*d*d)
    rw [hdd,sub_zero]
    abel
  have h₂ : d*j*d=d-d*r := by
    rw [hr,mul_sub,mul_sub,mul_one]
    change d*j*d=d-(d-d*(d*j)-d*(j*d))
    rw [← mul_assoc d d j,hd,zero_mul,sub_zero,← mul_assoc]
    abel
  have hpp : p*p=p-r*p := by
    change (d*j)*(d*j)=d*j-r*(d*j)
    rw [← mul_assoc,h₁,sub_mul,mul_assoc]
  have hqq : q*q=q-q*r := by
    change (j*d)*(j*d)=j*d-(j*d)*r
    rw [mul_assoc j d (j*d),← mul_assoc d j d,h₂,mul_sub,mul_assoc]
  have hpq : p*q=r*p-p*r := by
    have hq : q=1-p-r := by rw [hr]; abel
    rw [hq,mul_sub,mul_sub,mul_one,hpp]
    abel
  have he : normalizedContractionOperator d j*normalizedContractionOperator d j-1=d*d+p*p+q*q+j*(p*q)*j-1 := by
    unfold normalizedContractionOperator p q
    noncomm_ring
  rw [he,hd,zero_add,hpp,hqq,hpq]
  have hsum : p+q=1-r := by rw [hr]; abel
  calc
    _ = p+q-1-r*p-q*r+j*(r*p-p*r)*j := by abel
    _ = _ := by rw [hsum]; abel

end Ring
end Bost.Lafforgue
