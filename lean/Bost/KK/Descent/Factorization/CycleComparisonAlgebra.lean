module

public import Bost.KK.Descent.Factorization.MatrixRepresentation

@[expose] public noncomputable section

namespace Bost.KK.Factorization.MatrixPair

variable {R C : Type*} [Ring R] [StarRing R] [NonUnitalRing C] [StarRing C]

variable (D : MatrixPair (R:=R) (C:=C))

def positiveEntry (a : C) : R := D.p*D.rep a

def rowOp (i : Fin 2) : R := if i=0 then D.p else D.F*(1-D.p)

theorem rowOp_star (i : Fin 2) : star (D.rowOp i) = if i=0 then D.p else (1-D.p)*D.F := by
  fin_cases i <;> simp [rowOp,D.p_star,D.F_star,star_sub]

theorem odd_other : D.F*(1-D.p)=D.p*D.F := by
  rw [mul_sub,mul_one,D.F_odd,sub_mul,one_mul,sub_sub_cancel]

theorem positiveEntry_left (a : C) : D.p*D.positiveEntry a = D.positiveEntry a := by
  rw [positiveEntry,← mul_assoc,D.p_sq]

theorem positiveEntry_right (a : C) : D.positiveEntry a*D.p = D.positiveEntry a := by
  rw [positiveEntry,mul_assoc,← D.p_comm,← mul_assoc,D.p_sq]

theorem positiveEntry_star (a : C) : star (D.positiveEntry a)=D.positiveEntry (star a) := by
  rw [positiveEntry,star_mul,D.rep_star,D.p_star,← D.p_comm,positiveEntry]

theorem positiveEntry_mul (a b : C) : D.positiveEntry a*D.positiveEntry b=D.positiveEntry (a*b) := by
  rw [positiveEntry,positiveEntry,positiveEntry,map_mul,← mul_assoc,mul_assoc D.p (D.rep a),← D.p_comm,← mul_assoc,D.p_sq,mul_assoc]

theorem F_sq_comm (a : C) : (D.F*D.F)*D.rep a=D.rep a := by
  rw [mul_assoc,D.F_comm,← mul_assoc,D.F_comm,mul_assoc,D.F_sq_rep]

theorem F_sq_p_comm : (D.F*D.F)*D.p=D.p*(D.F*D.F) := by
  rw [mul_assoc,D.F_odd,← mul_assoc,D.odd_other,mul_assoc]

theorem complementary_idem : (1-D.p)*(1-D.p)=1-D.p := by
  rw [mul_sub,sub_mul (1:R) D.p D.p,one_mul,D.p_sq,sub_self,sub_zero,mul_one]

theorem complementary_left_zero : (1-D.p)*D.p=0 := by
  rw [sub_mul,one_mul,D.p_sq,sub_self]

theorem complementary_right_zero : D.p*(1-D.p)=0 := by
  rw [mul_sub,mul_one,D.p_sq,sub_self]

theorem row_mul_star (i j : Fin 2) (a : C) :
    D.rowOp i*star (D.rowOp j)*D.positiveEntry a =
      if i=j then D.positiveEntry a else 0 := by
  fin_cases i <;> fin_cases j
  · change D.p*star D.p*(D.p*D.rep a)=D.p*D.rep a
    rw [D.p_star,D.p_sq,← mul_assoc,D.p_sq]
  · change D.p*star (D.F*(1-D.p))*(D.p*D.rep a)=0
    rw [star_mul,star_sub,star_one,D.p_star,D.F_star,← mul_assoc D.p (1-D.p),D.complementary_right_zero,zero_mul,zero_mul]
  · change D.F*(1-D.p)*star D.p*(D.p*D.rep a)=0
    rw [D.p_star,mul_assoc D.F,D.complementary_left_zero,mul_zero,zero_mul]
  · change D.F*(1-D.p)*star (D.F*(1-D.p))*(D.p*D.rep a)=D.p*D.rep a
    calc
      _ = D.F*((1-D.p)*(1-D.p))*D.F*D.p*D.rep a := by
        rw [star_mul,star_sub,star_one,D.F_star,D.p_star]
        noncomm_ring
      _ = D.p*((D.F*D.F)*D.p)*D.rep a := by rw [D.complementary_idem,D.odd_other]; noncomm_ring
      _ = _ := by rw [D.F_sq_p_comm,← mul_assoc D.p D.p,D.p_sq,mul_assoc,D.F_sq_comm]

theorem matrixEntry_row_zero_one (a : C) :
    D.matrixEntry 0 1 a=star (D.rowOp 0)*D.positiveEntry a*D.rowOp 1 := by
  change D.p*D.rep a*D.F=star D.p*(D.p*D.rep a)*(D.F*(1-D.p))
  rw [D.p_star,← mul_assoc D.p D.p,D.p_sq,D.odd_other]
  symm
  calc
    _ = (D.p*D.rep a*D.p)*D.F := by noncomm_ring
    _ = D.p*D.rep a*D.F := by
      rw [mul_assoc D.p (D.rep a),← D.p_comm,← mul_assoc,D.p_sq]

theorem matrixEntry_row (i j : Fin 2) (a : C) :
    D.matrixEntry i j a=star (D.rowOp i)*D.positiveEntry a*D.rowOp j := by
  fin_cases i <;> fin_cases j
  · change D.p*D.rep a*1=star D.p*(D.p*D.rep a)*D.p
    rw [mul_one,D.p_star,← mul_assoc,D.p_sq,mul_assoc,← D.p_comm,← mul_assoc,D.p_sq]
  · exact matrixEntry_row_zero_one D a
  · change D.matrixEntry 1 0 a = star (D.rowOp 1)*D.positiveEntry a*D.rowOp 0
    have h := congrArg star (matrixEntry_row_zero_one D (star a))
    rw [D.matrixEntry_star,star_star,star_mul,star_mul,star_star,D.positiveEntry_star,star_star,← mul_assoc] at h
    exact h
  · change (1-D.p)*D.rep a*1=star (D.F*(1-D.p))*(D.p*D.rep a)*(D.F*(1-D.p))
    rw [star_mul,star_sub,star_one,D.p_star,D.F_star,mul_one]
    symm
    calc
      _ = (1-D.p)*(D.F*D.p)*D.rep a*(D.F*(1-D.p)) := by noncomm_ring
      _ = (1-D.p)*D.F*D.rep a*(D.F*(1-D.p)) := by
        rw [D.F_odd,← mul_assoc (1-D.p) (1-D.p),D.complementary_idem]
      _ = (1-D.p)*(D.rep a*(D.F*D.F))*(1-D.p) := by
        rw [mul_assoc (1-D.p) D.F,D.F_comm]
        noncomm_ring
      _ = _ := by
        rw [D.F_sq_rep,mul_assoc,mul_sub,mul_one,← D.p_comm,mul_sub,← mul_assoc,D.complementary_left_zero,zero_mul,sub_zero]

end Bost.KK.Factorization.MatrixPair
