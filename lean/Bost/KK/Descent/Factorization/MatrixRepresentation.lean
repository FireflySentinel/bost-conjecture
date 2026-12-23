module

public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public noncomputable section

namespace Bost.KK.Factorization

variable {R C : Type*} [Ring R] [StarRing R] [NonUnitalRing C] [StarRing C]

structure MatrixPair where
  rep : C →ₙ+* R
  rep_star : ∀ a, star (rep a)=rep (star a)
  p : R
  p_star : star p=p
  p_sq : p*p=p
  F : R
  F_star : star F=F
  F_odd : F*p=(1-p)*F
  p_comm : ∀ a, p*rep a=rep a*p
  F_comm : ∀ a, F*rep a=rep a*F
  F_sq_rep : ∀ a, rep a*(F*F)=rep a

namespace MatrixPair

variable (D : MatrixPair (R:=R) (C:=C))

def projection (i : Fin 2) : R := if i=0 then D.p else 1-D.p

def switch (i j : Fin 2) : R := if i=j then 1 else D.F

def flipIndex (i j k : Fin 2) : Fin 2 := if i=j then k else 1-k

theorem projection_star (i : Fin 2) : star (D.projection i)=D.projection i := by
  fin_cases i <;> simp [projection,D.p_star]

theorem projection_mul (i j : Fin 2) : D.projection i * D.projection j = if i=j then D.projection i else 0 := by
  fin_cases i <;> fin_cases j <;> simp [projection,mul_sub,sub_mul,D.p_sq]

theorem projection_comm (i : Fin 2) (a : C) : D.projection i * D.rep a = D.rep a * D.projection i := by
  fin_cases i <;> simp [projection,mul_sub,sub_mul,D.p_comm]

theorem switch_star (i j : Fin 2) : star (D.switch i j)=D.switch j i := by
  by_cases hij : i=j <;> simp [switch,hij,eq_comm,D.F_star]

theorem switch_comm (i j : Fin 2) (a : C) : D.switch i j * D.rep a = D.rep a * D.switch i j := by
  by_cases hij : i=j <;> simp [switch,hij,D.F_comm]

theorem switch_projection (i j k : Fin 2) : D.switch i j * D.projection k = D.projection (flipIndex i j k) * D.switch i j := by
  have h : D.F*(1-D.p)=D.p*D.F := by rw [mul_sub,mul_one,D.F_odd,sub_mul,one_mul,sub_sub_cancel]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [projection,switch,flipIndex,D.F_odd,h]

theorem flip_eq_left (i j : Fin 2) : flipIndex i j j=i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem flip_ne_left (i j k : Fin 2) (h : j≠k) : flipIndex i j k≠i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [flipIndex]

theorem switch_mul_rep (i j k : Fin 2) (a : C) :
    D.rep a * (D.switch i j * D.switch j k) = D.rep a * D.switch i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [switch,D.F_sq_rep]

def matrixEntry (i j : Fin 2) (a : C) : R := D.projection i * D.rep a * D.switch i j

theorem matrixEntry_add (i j : Fin 2) (a b : C) : D.matrixEntry i j (a+b)=D.matrixEntry i j a+D.matrixEntry i j b := by
  simp only [matrixEntry,map_add,mul_add,add_mul]

theorem matrixEntry_star (i j : Fin 2) (a : C) : star (D.matrixEntry i j a)=D.matrixEntry j i (star a) := by
  rw [matrixEntry,matrixEntry,star_mul,star_mul,D.projection_star,D.switch_star,D.rep_star]
  calc D.switch j i * (D.rep (star a)*D.projection i)
      = (D.switch j i * D.projection i)*D.rep (star a) := by rw [← D.projection_comm,mul_assoc]
    _ = (D.projection j * D.switch j i)*D.rep (star a) := by rw [switch_projection,flip_eq_left]
    _ = _ := by rw [mul_assoc,D.switch_comm,← mul_assoc]

theorem matrixEntry_mul (i j k l : Fin 2) (a b : C) :
    D.matrixEntry i j a * D.matrixEntry k l b = if j=k then D.matrixEntry i l (a*b) else 0 := by
  calc D.matrixEntry i j a * D.matrixEntry k l b
      = D.projection i * D.rep a * (D.switch i j * D.projection k) * D.rep b * D.switch k l := by
        unfold matrixEntry; noncomm_ring
    _ = D.projection i * D.projection (flipIndex i j k) * D.rep (a*b) * (D.switch i j * D.switch k l) := by
      rw [D.switch_projection]
      simp only [mul_assoc]
      rw [← mul_assoc (D.switch i j) (D.rep b),D.switch_comm]
      simp only [mul_assoc]
      rw [← mul_assoc (D.rep a) (D.projection (flipIndex i j k)),← D.projection_comm]
      simp only [mul_assoc, map_mul]
    _ = _ := by
      by_cases h : j=k
      · subst k
        rw [ite_eq_left rfl,flip_eq_left,D.projection_mul,ite_eq_left rfl,mul_assoc,D.switch_mul_rep,← mul_assoc]
        rfl
      · rw [ite_eq_right h,D.projection_mul,ite_eq_right (flip_ne_left i j k h).symm,zero_mul,zero_mul]

theorem matrixEntry_sum_mul (A B : Fin 2 → Fin 2 → C) :
    (∑ i : Fin 2, ∑ j : Fin 2, D.matrixEntry i j (∑ k : Fin 2, A i k*B k j)) =
      (∑ i : Fin 2, ∑ j : Fin 2, D.matrixEntry i j (A i j))*
      (∑ i : Fin 2, ∑ j : Fin 2, D.matrixEntry i j (B i j)) := by
  simp [Fin.sum_univ_two,MatrixPair.matrixEntry_add,mul_add,add_mul,MatrixPair.matrixEntry_mul]
  abel

end MatrixPair
end Bost.KK.Factorization
