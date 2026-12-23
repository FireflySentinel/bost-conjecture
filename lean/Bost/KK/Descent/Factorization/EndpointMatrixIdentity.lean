module

public import Bost.KK.Descent.Factorization.ComparisonMatrix

@[expose] public noncomputable section

open scoped Matrix

namespace Bost.KK.Factorization


section EndpointMatrix

variable {R : Type*} [Ring R] [StarRing R]

def endpointMatrix (p q : R) : Matrix (Fin 3) (Fin 3) R := !![q,p,0;0,0,1;-p,-q,0]

omit [StarRing R] in
theorem endpointMatrix_map {S : Type*} [Ring S] (f : R →+* S) (p q : R) :
    (endpointMatrix p q).map f = endpointMatrix (f p) (f q) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [endpointMatrix]

theorem endpointMatrix_unitary (p q : R)
    (hp : star p=p) (hq : star q=q) (hp₂ : p*p=p) (hq₂ : q*q=q)
    (hpq : p*q=0) (hqp : q*p=0) (h : p+q=1) :
    (endpointMatrix p q)ᴴ*endpointMatrix p q=1 ∧ endpointMatrix p q*(endpointMatrix p q)ᴴ=1 := by
  have h' : q+p=1 := (add_comm q p).trans h
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [endpointMatrix,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_three,
      hp,hq,hp₂,hq₂,hpq,hqp,h,h',neg_mul,mul_neg]

omit [StarRing R] in
theorem endpointMatrix_grading (p q Γ : R) (hp : p*Γ=p) (hq : q*Γ= -q) :
    endpointMatrix p q*comparisonRep (-Γ) Γ 0 0 (-1) = comparisonGrade*endpointMatrix p q := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [endpointMatrix,comparisonRep,comparisonGrade,Matrix.mul_apply,Fin.sum_univ_three,
      mul_neg,neg_mul,hp,hq]

omit [StarRing R] in
theorem endpointMatrix_rep (p q a : R)
    (h₁ : p*a*p=p*a) (h₂ : p*a*q=0) (h₃ : q*a*q=q*a) (h₄ : q*a*p=0) :
    endpointMatrix p q*comparisonRep a 0 0 0 0 = comparisonRep (q*a) 0 0 0 (p*a)*endpointMatrix p q := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [endpointMatrix,comparisonRep,Matrix.mul_apply,Fin.sum_univ_three,neg_mul,mul_neg,h₁,h₂,h₃,h₄]

theorem endpointMatrix_op (p q F : R) (hq : star q=q) (hF : star F=F)
    (h₀ : q*F*p=q*F) (h₁ : q*F*q=0) (h₂ : F*q*q=p*F) (h₃ : F*q*p=0) :
    endpointMatrix p q*comparisonRep (-F) 0 0 0 0 = comparisonOperator 0 (F*q)*endpointMatrix p q := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [endpointMatrix,comparisonRep,comparisonOperator,Matrix.mul_apply,Fin.sum_univ_three,
      hq,hF,neg_mul,mul_neg,h₀,h₁,h₂,h₃]

end EndpointMatrix
end Bost.KK.Factorization
