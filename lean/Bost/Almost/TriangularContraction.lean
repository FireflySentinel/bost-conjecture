module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace Bost.Lafforgue

variable {R : Type*} [Ring R]

theorem contraction_projections {d J : R} (hd : d*d = 0) (h : d*J + J*d = 1) :
    (d*J)*(d*J) = d*J ∧ (J*d)*(J*d) = J*d ∧ (d*J)*(J*d) = 0 ∧ (J*d)*(d*J) = 0 := by
  let P := d*J
  let Q := J*d
  have hQP : Q*P = 0 := by
    change (J*d)*(d*J) = 0
    calc (J*d)*(d*J) = J*(d*d)*J := by noncomm_ring
      _ = 0 := by rw [hd, mul_zero, zero_mul]
  have hP : P = 1-Q := eq_sub_of_add_eq h
  have hPQ : P*Q = 0 := by
    calc P*Q = (1-Q)*Q := congrArg (· * Q) hP
      _ = Q*(1-Q) := by noncomm_ring
      _ = 0 := (congrArg (Q * ·) hP.symm).trans hQP
  refine ⟨?_, ?_, hPQ, hQP⟩
  · change P*P = P
    conv_rhs => rw [← mul_one P, ← h]
    change P*P = P*(P+Q)
    rw [mul_add,hPQ,add_zero]
  · change Q*Q = Q
    conv_rhs => rw [← mul_one Q, ← h]
    change Q*Q = Q*(P+Q)
    rw [mul_add,hQP,zero_add]

theorem contraction_normalize {d J : R} (hd : d*d = 0) (h : d*J + J*d = 1) :
    d*(J*d*J) = d*J ∧ (J*d*J)*d = J*d ∧ (J*d*J)*(J*d*J) = 0 := by
  obtain ⟨hP, hQ, hPQ, _⟩ := contraction_projections hd h
  refine ⟨?_, ?_, ?_⟩
  · calc d*(J*d*J) = (d*J)*(d*J) := by noncomm_ring
      _ = d*J := hP
  · calc (J*d*J)*d = (J*d)*(J*d) := by noncomm_ring
      _ = J*d := hQ
  · calc (J*d*J)*(J*d*J) = J*((d*J)*(J*d))*J := by noncomm_ring
      _ = 0 := by rw [hPQ, mul_zero, zero_mul]

theorem contraction_d_projection {d J : R} (hd : d*d = 0) (h : d*J + J*d = 1) :
    (d*J)*d = d ∧ d*(d*J) = 0 := by
  have hz : d*(d*J) = 0 := by rw [← mul_assoc, hd, zero_mul]
  refine ⟨?_, hz⟩
  calc (d*J)*d = d*(d*J + J*d) := by rw [mul_add, hz, zero_add, mul_assoc]
    _ = d := by rw [h,mul_one]

theorem contraction_triangular {d J A : R} (hd : d*d = 0) (h : d*J + J*d = 1)
    (hA : A*d = d*A) :
    (1-d*J)*A*(d*J) = 0 := by
  have hp := (contraction_d_projection hd h).1
  calc (1-d*J)*A*(d*J) = ((1-d*J)*(A*d))*J := by noncomm_ring
    _ = ((1-d*J)*(d*A))*J := by rw [hA]
    _ = (d-(d*J)*d)*A*J := by noncomm_ring
    _ = 0 := by rw [hp, sub_self, zero_mul, zero_mul]

variable [Algebra ℂ R]

def contractionDeform (P : R) (s : ℂ) (A : R) : R := A + (s-1) • (P*A*(1-P))

@[simp] theorem contractionDeform_one (P A : R) : contractionDeform P 1 A = A := by
  simp [contractionDeform]

theorem contractionDeform_id {P : R} (hP : P*P = P) (s : ℂ) : contractionDeform P s 1 = 1 := by
  have h : P*(1-P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  simp [contractionDeform, h]

theorem contractionDeform_mul {P A B : R} (hP : P*P = P)
    (hA : (1-P)*A*P = 0) (hB : (1-P)*B*P = 0) (s : ℂ) :
    contractionDeform P s (A*B) = contractionDeform P s A * contractionDeform P s B := by
  let Q := 1-P
  have hQP : Q*P = 0 := by change (1-P)*P = 0; rw [sub_mul, one_mul, hP, sub_self]
  have hAQ : A*P = P*A*P := by
    have h : A*P - P*A*P = Q*A*P := by change _ = (1-P)*A*P; noncomm_ring
    exact sub_eq_zero.mp (h.trans hA)
  have hQB : Q*B = Q*B*Q := by
    have h : Q*B - Q*B*Q = Q*B*P := by change _ - _*(1-P) = _; noncomm_ring
    exact sub_eq_zero.mp (h.trans hB)
  have hO : P*(A*B)*Q = A*(P*B*Q) + (P*A*Q)*B := by
    calc P*(A*B)*Q = P*A*(P + Q)*B*Q := by
          have h : P+Q = 1 := by dsimp [Q]; abel
          rw [h, mul_one, mul_assoc P A B]
      _ = ((P*A*P)*B)*Q + P*A*(Q*B*Q) := by noncomm_ring
      _ = _ := by rw [← hAQ, ← hQB]; noncomm_ring
  have hOO : (P*A*Q)*(P*B*Q) = 0 := by
    calc (P*A*Q)*(P*B*Q) = P*A*(Q*P)*B*Q := by noncomm_ring
      _ = 0 := by rw [hQP, mul_zero, zero_mul, zero_mul]
  change A*B + (s-1) • (P*(A*B)*Q) = (A+(s-1) • (P*A*Q))*(B+(s-1) • (P*B*Q))
  simp only [hO, smul_add, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, hOO, smul_zero, add_zero]
  abel

end Bost.Lafforgue

namespace Bost.Lafforgue

variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem contractionDeform_eq_diagonal {P A : R} (_ : P*P = P) (hA : (1-P)*A*P = 0) :
    contractionDeform P 0 A = P*A*P + (1-P)*A*(1-P) := by
  let Q := 1-P
  have h : P+Q = 1 := by dsimp [Q]; abel
  change A + ((0:ℂ)-1) • (P*A*Q) = P*A*P+Q*A*Q
  rw [zero_sub,neg_one_smul,← sub_eq_add_neg]
  have he : A = (P+Q)*A*(P+Q) := by rw [h,one_mul,mul_one]
  calc A-P*A*Q = (P+Q)*A*(P+Q)-P*A*Q := congrArg (fun T => T-P*A*Q) he
    _ = P*A*P+P*A*Q+Q*A*P+Q*A*Q-P*A*Q := by noncomm_ring
    _ = P*A*P+Q*A*Q := by rw [show Q*A*P = 0 from hA]; abel

omit [Algebra ℂ R] in
theorem contractionNormalized_commute {d J A : R} (hd : d*d = 0) (h : d*J + J*d = 1)
    (hAd : A*d = d*A) (hAp : A*(d*J) = (d*J)*A) :
    A*(d+J*d*J) = (d+J*d*J)*A := by
  let K := J*d*J
  let P := d*J
  let Q := J*d
  have hP : P+Q = 1 := h
  obtain ⟨hPP,hQQ,hPQ,hQP⟩ := contraction_projections hd h
  obtain ⟨hdK,hKd,hKK⟩ := contraction_normalize hd h
  have hAQ : A*Q = Q*A := by
    have hq : Q = 1-P := eq_sub_of_add_eq' h
    rw [hq,mul_sub,sub_mul,mul_one,one_mul,hAp]
  have hKQ : Q*K = K := by
    change (J*d)*(J*d*J) = J*d*J
    calc (J*d)*(J*d*J) = ((J*d)*(J*d))*J := by noncomm_ring
      _ = _ := by rw [hQQ]
  have hKP : K*P = K := by
    change (J*d*J)*(d*J) = J*d*J
    calc (J*d*J)*(d*J) = J*((d*J)*(d*J)) := by noncomm_ring
      _ = _ := by rw [hPP]; noncomm_ring
  have hAK : A*K = K*A := by
    calc A*K = A*(Q*K) := by rw [hKQ]
      _ = (Q*A)*K := by rw [← mul_assoc,hAQ]
      _ = (K*d)*A*K := by rw [hKd]
      _ = K*(d*A)*K := by noncomm_ring
      _ = K*(A*d)*K := by rw [hAd]
      _ = K*A*(d*K) := by noncomm_ring
      _ = K*A*P := by rw [hdK]
      _ = K*(P*A) := by rw [mul_assoc,hAp]
      _ = K*A := by rw [← mul_assoc,hKP]
  change A*(d+K) = (d+K)*A
  rw [mul_add,add_mul,hAd,hAK]

theorem contractionDiagonal_commute {d J A : R} (hd : d*d = 0) (h : d*J + J*d = 1)
    (hA : A*d = d*A) : contractionDeform (d*J) 0 A * (d+J*d*J) = (d+J*d*J) * contractionDeform (d*J) 0 A := by
  have hP := (contraction_projections hd h).1
  have hT := contraction_triangular hd h hA
  let P := d*J
  let Q := 1-P
  have hdP : d*P = 0 := (contraction_d_projection hd h).2
  have hPd : P*d = d := (contraction_d_projection hd h).1
  have hQd : Q*d = 0 := by dsimp [Q]; rw [sub_mul,one_mul,hPd,sub_self]
  have hPd' : d*P = 0 := hdP
  have hPQ : P*Q = 0 := by dsimp [Q]; rw [mul_sub,mul_one,hP,sub_self]
  have hQP : Q*P = 0 := by dsimp [Q]; rw [sub_mul,one_mul,hP,sub_self]
  let B := P*A*Q
  have hB : contractionDeform P 0 A = A-B := by
    change A+((0:ℂ)-1) • B = A-B
    rw [zero_sub,neg_one_smul,sub_eq_add_neg]
  apply contractionNormalized_commute hd h
  · change contractionDeform P 0 A*d = d*contractionDeform P 0 A
    have h1 : B*d = 0 := by change P*A*Q*d = 0; rw [mul_assoc (P*A) Q d,hQd,mul_zero]
    have h2 : d*B = 0 := by change d*(P*A*Q) = 0; rw [← mul_assoc,← mul_assoc,hdP,zero_mul,zero_mul]
    calc
      _ = (A-B)*d := congrArg (· * d) hB
      _ = A*d-B*d := sub_mul A B d
      _ = d*A-d*B := by rw [h1,h2,hA]
      _ = d*(A-B) := (mul_sub d A B).symm
      _ = _ := congrArg (d * ·) hB.symm
  · change contractionDeform P 0 A*P = P*contractionDeform P 0 A
    have h1 : B*P = 0 := by change P*A*Q*P = 0; rw [mul_assoc (P*A) Q P,hQP,mul_zero]
    have h2 : P*B = B := by change P*(P*A*Q) = P*A*Q; rw [← mul_assoc,← mul_assoc,hP]
    have hp : Q*A*P = 0 := hT
    have hAP : A*P = P*A-B := by
      calc A*P = (P+Q)*A*P := by dsimp [Q]; rw [add_sub_cancel,one_mul]
        _ = P*A*P := by rw [add_mul,add_mul,hp,add_zero]
        _ = P*A-B := by dsimp [B,Q]; rw [mul_sub,mul_one,sub_sub_cancel]
    calc
      _ = (A-B)*P := congrArg (· * P) hB
      _ = A*P-B*P := sub_mul A B P
      _ = P*A-P*B := by rw [h1,h2,sub_zero,hAP]
      _ = P*(A-B) := (mul_sub P A B).symm
      _ = _ := congrArg (P * ·) hB.symm

end Bost.Lafforgue

namespace Bost.Lafforgue

theorem contractionDeform_commute_with {R : Type*} [Ring R] [Algebra ℂ R] (P A S : R) (t : ℂ)
    (hP : P*S = S*P) (hA : A*S = S*A) : contractionDeform P t A*S = S*contractionDeform P t A := by
  have hQ : (1-P)*S = S*(1-P) := by rw [sub_mul,mul_sub,one_mul,mul_one,hP]
  have h : (P*A*(1-P))*S = S*(P*A*(1-P)) := by
    calc (P*A*(1-P))*S = P*A*((1-P)*S) := by noncomm_ring
      _ = P*A*(S*(1-P)) := by rw [hQ]
      _ = P*(A*S)*(1-P) := by noncomm_ring
      _ = P*(S*A)*(1-P) := by rw [hA]
      _ = (P*S)*A*(1-P) := by noncomm_ring
      _ = (S*P)*A*(1-P) := by rw [hP]
      _ = _ := by noncomm_ring
  rw [contractionDeform,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,h,hA]

end Bost.Lafforgue
