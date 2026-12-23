module

public import Bost.KK.Descent.Factorization.CycleComparisonAlgebra
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Star.BigOperators

@[expose] public noncomputable section

open scoped Matrix

namespace Bost.KK.Factorization

variable {R : Type*} [Ring R] [StarRing R]

def comparisonRep (T a b c d : R) : Matrix (Fin 3) (Fin 3) R :=
  !![T, 0, 0; 0, a, b; 0, c, d]

omit [StarRing R] in
theorem comparisonRep_zero : comparisonRep (0:R) 0 0 0 0=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comparisonRep]

omit [StarRing R] in
theorem comparisonRep_add (T a b c d U e f g h : R) :
    comparisonRep (T+U) (a+e) (b+f) (c+g) (d+h) =
      comparisonRep T a b c d+comparisonRep U e f g h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comparisonRep,Matrix.add_apply]

omit [StarRing R] in
theorem comparisonRep_smul {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 R]
    (t : 𝕜) (T a b c d : R) :
    comparisonRep (t • T) (t • a) (t • b) (t • c) (t • d)=t • comparisonRep T a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comparisonRep,Matrix.smul_apply]

theorem comparisonRep_star (T a b c d : R) :
    comparisonRep (star T) (star a) (star c) (star b) (star d) =
      (comparisonRep T a b c d)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comparisonRep,Matrix.conjTranspose_apply]

def comparisonOperator (U V : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, star U, star V; U, 0, 0; V, 0, 0]

theorem comparisonOperator_product_diff (p u v T a b c d : R) :
    (comparisonOperator p u-comparisonOperator p v)*comparisonRep T a b c d =
      !![0,star (u-v)*c,star (u-v)*d;0,0,0;(u-v)*T,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comparisonOperator,comparisonRep,Matrix.mul_apply,Fin.sum_univ_three,star_sub,sub_mul]

def comparisonGrade : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 0, -1, 0; 0, 0, -1]

theorem comparisonOperator_star (U V : R) :
    (comparisonOperator U V)ᴴ=comparisonOperator U V := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comparisonOperator]

theorem comparisonGrade_star :
    (comparisonGrade : Matrix (Fin 3) (Fin 3) R)ᴴ=comparisonGrade := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comparisonGrade]

omit [StarRing R] in
theorem comparisonGrade_square :
    (comparisonGrade : Matrix (Fin 3) (Fin 3) R)*comparisonGrade=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comparisonGrade,Matrix.mul_apply,Fin.sum_univ_three]

omit [StarRing R] in
theorem comparisonRep_even (T a b c d : R) :
    comparisonGrade*comparisonRep T a b c d=comparisonRep T a b c d*comparisonGrade := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comparisonGrade,comparisonRep,Matrix.mul_apply,Fin.sum_univ_three,neg_mul,mul_neg]

theorem comparisonOperator_odd (U V : R) :
    comparisonGrade*comparisonOperator U V= -(comparisonOperator U V*comparisonGrade) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comparisonGrade,comparisonOperator,Matrix.mul_apply,Fin.sum_univ_three,mul_neg,neg_mul]

omit [StarRing R] in
theorem comparison_product (T a b c d T' a' b' c' d' : R) :
    comparisonRep T a b c d * comparisonRep T' a' b' c' d' =
      comparisonRep (T*T') (a*a'+b*c') (a*b'+b*d') (c*a'+d*c') (c*b'+d*d') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comparisonRep,Matrix.mul_apply,Fin.sum_univ_three]

omit [StarRing R] in
theorem comparisonRep_map {S : Type*} [Ring S] [StarRing S] (f : R →+* S)
    (T a b c d : R) :
    (comparisonRep T a b c d).map f =
      comparisonRep (f T) (f a) (f b) (f c) (f d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comparisonRep]

theorem comparisonOperator_map {S : Type*} [Ring S] [StarRing S] (f : R →+* S)
    (hf : ∀ x, f (star x)=star (f x)) (U V : R) :
    (comparisonOperator U V).map f=comparisonOperator (f U) (f V) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comparisonOperator,hf]

theorem comparison_zero_comm (p q F r : R) (hp : star p=p) (hq : star q=q)
    (hpr : p*r=r) (hrp : r*p=r) (hqr : q*r=0) (hrq : r*q=0) :
    comparisonOperator p (F*q)*comparisonRep r r 0 0 0 =
      comparisonRep r r 0 0 0*comparisonOperator p (F*q) := by
  have h₁ : F*q*r=0 := by rw [mul_assoc,hqr,mul_zero]
  have h₂ : r*(star q*star F)=0 := by
    rw [hq,← mul_assoc,hrq,zero_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comparisonRep,comparisonOperator,Matrix.mul_apply,Fin.sum_univ_three,star_mul,hp,hpr,hrp,h₁,h₂]

theorem comparison_zero_square (p q F r : R) (hp : star p=p) (hq : star q=q)
    (hpr : p*r=r) (hqr : q*r=0) (hqp : q*p=0) (hF : star F=F) :
    comparisonOperator p (F*q)*comparisonOperator p (F*q)*comparisonRep r r 0 0 0 =
      comparisonRep r r 0 0 0 := by
  have h₁ : F*q*r=0 := by rw [mul_assoc,hqr,mul_zero]
  have h₃ : p*p*r=r := by rw [mul_assoc,hpr,hpr]
  have h₄ : q*F*(F*q)*r=0 := by rw [mul_assoc,h₁,mul_zero]
  have h₆ : F*q*p*r=0 := by rw [mul_assoc F q p,hqp,mul_zero,zero_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comparisonRep,comparisonOperator,Matrix.mul_apply,Fin.sum_univ_three,star_mul,hp,hq,hF,h₃,h₄,h₆,add_mul]


section Defects

variable {C : Type*} [NonUnitalRing C] [StarRing C]
  (D : MatrixPair (R:=R) (C:=C)) (A : Fin 2 → Fin 2 → C)

local notation "u" => D.rowOp 0
local notation "v" => D.rowOp 1
local notation "r" => D.positiveEntry
local notation "S" => comparisonOperator (D.rowOp 0) (D.rowOp 1)

def comparisonQuotientRep : Matrix (Fin 3) (Fin 3) R :=
  comparisonRep (∑ i : Fin 2, ∑ j : Fin 2, D.matrixEntry i j (A i j))
    (r (A 0 0)) (r (A 0 1)) (r (A 1 0)) (r (A 1 1))

theorem comparison_lower_comm (i : Fin 2) :
    D.rowOp i*(∑ k : Fin 2, ∑ l : Fin 2, D.matrixEntry k l (A k l)) =
      ∑ j : Fin 2, r (A i j)*D.rowOp j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [D.matrixEntry_row]
    calc
      _ = (D.rowOp i*star (D.rowOp i)*r (A i j))*D.rowOp j := by noncomm_ring
      _ = _ := by rw [D.row_mul_star]; simp
  · intro k _ hk
    rw [D.matrixEntry_row]
    calc
      _ = (D.rowOp i*star (D.rowOp k)*r (A k j))*D.rowOp j := by noncomm_ring
      _ = 0 := by rw [D.row_mul_star,ite_eq_right (Ne.symm hk),zero_mul]
  · simp

theorem comparison_upper_comm (i : Fin 2) :
    (∑ k : Fin 2, ∑ l : Fin 2, D.matrixEntry k l (A k l))*star (D.rowOp i) =
      ∑ j : Fin 2, star (D.rowOp j)*r (A j i) := by
  have h := congrArg star (comparison_lower_comm D (fun j k => star (A k j)) i)
  simp only [star_mul,star_sum,D.matrixEntry_star,star_star,D.positiveEntry_star] at h
  rw [Finset.sum_comm] at h
  exact h

theorem comparisonQuotient_comm :
    S * comparisonQuotientRep D A = comparisonQuotientRep D A * S := by
  have h₀ := comparison_lower_comm D A 0
  have h₁ := comparison_lower_comm D A 1
  have k₀ := comparison_upper_comm D A 0
  have k₁ := comparison_upper_comm D A 1
  simp only [Fin.sum_univ_two] at h₀ h₁ k₀ k₁
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comparisonQuotientRep,comparisonOperator,comparisonRep,Matrix.mul_apply,
      Fin.sum_univ_three,Fin.sum_univ_two,h₀,h₁,k₀,k₁]

theorem comparison_upper_sq :
    (star u*u+star v*v) * (∑ k : Fin 2, ∑ l : Fin 2, D.matrixEntry k l (A k l)) =
      ∑ k : Fin 2, ∑ l : Fin 2, D.matrixEntry k l (A k l) := by
  rw [add_mul, mul_assoc, mul_assoc, comparison_lower_comm, comparison_lower_comm]
  simp only [Fin.sum_univ_two,mul_add,← mul_assoc,← D.matrixEntry_row]

theorem comparisonQuotient_square :
    S*S*comparisonQuotientRep D A = comparisonQuotientRep D A := by
  have h := comparison_upper_sq D A
  simp only [Fin.sum_univ_two] at h
  have r₀₀ (a : C) : u*star u*r a=r a := D.row_mul_star 0 0 a
  have r₀₁ (a : C) : u*star v*r a=0 := D.row_mul_star 0 1 a
  have r₁₀ (a : C) : v*star u*r a=0 := D.row_mul_star 1 0 a
  have r₁₁ (a : C) : v*star v*r a=r a := D.row_mul_star 1 1 a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comparisonQuotientRep,comparisonOperator,comparisonRep,Matrix.mul_apply,
      Fin.sum_univ_three,Fin.sum_univ_two,h,r₀₀,r₀₁,r₁₀,r₁₁]

end Defects

end Bost.KK.Factorization
