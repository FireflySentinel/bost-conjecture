module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Bost.Asymptotic

structure CalkinElements (Q : Type*) [Ring Q] [StarRing Q] where
  m : Q
  n : Q
  p : Q
  s : Q
  left_adjoint : star m = m
  right_adjoint : star n = n
  left_first : Commute m p
  left_second : Commute m s
  right_first : Commute n p
  right_second : Commute n s
  second_adjoint : n * star s = n * s
  first_adjoint : m * star p = m * p
  second_square : n * (s * s) = n * s
  commutator : n * (p * s) = n * (s * p)

namespace CalkinElements

variable {Q : Type*} [Ring Q] [StarRing Q] (h : CalkinElements Q)

def firstSymmetry : Q := h.p + star h.p - 1

def secondSymmetry : Q := h.s + star h.s - 1

theorem commute_star {a b : Q} (ha : star a = a) (hab : Commute a b) : Commute a (star b) := by
  have e := congrArg star hab.eq
  rw [star_mul, star_mul, ha] at e
  exact e.symm

theorem left_symmetry : Commute h.m h.firstSymmetry :=
  (h.left_first.add_right (commute_star h.left_adjoint h.left_first)).sub_right
    (Commute.one_right _)

theorem left_symmetry_second : Commute h.m h.secondSymmetry :=
  (h.left_second.add_right (commute_star h.left_adjoint h.left_second)).sub_right
    (Commute.one_right _)

theorem right_symmetry : Commute h.n h.firstSymmetry :=
  (h.right_first.add_right (commute_star h.right_adjoint h.right_first)).sub_right
    (Commute.one_right _)

theorem right_symmetry_second : Commute h.n h.secondSymmetry :=
  (h.right_second.add_right (commute_star h.right_adjoint h.right_second)).sub_right
    (Commute.one_right _)

theorem second_reduce : h.n * h.secondSymmetry = h.n * (2 * h.s - 1) := by
  rw [secondSymmetry, mul_sub, mul_sub, mul_add, h.second_adjoint, two_mul, mul_add]

theorem second_symmetry_square : h.n * (h.secondSymmetry * h.secondSymmetry) = h.n := by
  have c : Commute h.n (2 * h.s - 1) :=
    ((Commute.ofNat_right h.n 2).mul_right h.right_second).sub_right (Commute.one_right _)
  have e : h.n * ((2 * h.s - 1) * (2 * h.s - 1)) = h.n := by
    have e1 : (2 * h.s - 1) * (2 * h.s - 1) = 4 * (h.s * h.s) - 4 * h.s + 1 := by noncomm_ring
    have e2 : h.n * (4 * (h.s * h.s)) = 4 * (h.n * (h.s * h.s)) := by
      rw [← mul_assoc, (Commute.ofNat_right h.n 4).eq, mul_assoc]
    have e3 : h.n * (4 * h.s) = 4 * (h.n * h.s) := by
      rw [← mul_assoc, (Commute.ofNat_right h.n 4).eq, mul_assoc]
    rw [e1, mul_add, mul_sub, mul_one, e2, e3, h.second_square, sub_self, zero_add]
  calc h.n * (h.secondSymmetry * h.secondSymmetry)
      = h.n * h.secondSymmetry * h.secondSymmetry := (mul_assoc _ _ _).symm
    _ = (2 * h.s - 1) * (h.n * h.secondSymmetry) := by
        rw [h.second_reduce, c.eq, mul_assoc, h.second_reduce, c.eq]
    _ = (2 * h.s - 1) * (h.n * (2 * h.s - 1)) := by rw [h.second_reduce]
    _ = h.n * ((2 * h.s - 1) * (2 * h.s - 1)) := by rw [← mul_assoc, ← c.eq, mul_assoc]
    _ = h.n := e

theorem adjoint_commutator : h.n * (star h.p * h.s) = h.n * (h.s * star h.p) := by
  have h1 : h.n * (h.p * star h.s) = h.n * (star h.s * h.p) := by
    have c : h.n * (star h.s * h.p) = h.n * (h.s * h.p) := by
      rw [← mul_assoc, h.second_adjoint, mul_assoc]
    have d : h.n * (h.p * star h.s) = h.n * (h.p * h.s) := by
      rw [← mul_assoc, h.right_first.eq, mul_assoc, h.second_adjoint, ← mul_assoc,
        ← h.right_first.eq, mul_assoc]
    rw [c, d, h.commutator]
  have h2 := congrArg star h1
  simp only [star_mul, star_star, h.right_adjoint] at h2
  have np := commute_star h.right_adjoint h.right_first
  have c1 : h.n * (h.s * star h.p) = h.s * star h.p * h.n := (h.right_second.mul_right np).eq
  have c2 : h.n * (star h.p * h.s) = star h.p * h.s * h.n := (np.mul_right h.right_second).eq
  rw [c1, c2, h2]

theorem symmetry_commutator : h.n * (h.firstSymmetry * h.secondSymmetry) =
    h.n * (h.secondSymmetry * h.firstSymmetry) := by
  have h0 : h.n * (h.firstSymmetry * h.s) = h.n * (h.s * h.firstSymmetry) := by
    rw [firstSymmetry]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, h.commutator,
      h.adjoint_commutator]
  have h2 : h.n * (h.firstSymmetry * star h.s) = h.n * (h.firstSymmetry * h.s) := by
    rw [← mul_assoc, h.right_symmetry.eq, mul_assoc, h.second_adjoint, ← mul_assoc,
      ← h.right_symmetry.eq, mul_assoc]
  have h3 : h.n * (star h.s * h.firstSymmetry) = h.n * (h.s * h.firstSymmetry) := by
    rw [← mul_assoc, h.second_adjoint, mul_assoc]
  rw [secondSymmetry]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, h2, h3, h0]

theorem anticommutator_first (hm : h.m * (h.firstSymmetry * h.firstSymmetry) = h.m) :
    h.firstSymmetry * (h.m * h.firstSymmetry) + h.m * h.firstSymmetry * h.firstSymmetry =
      h.m + h.m := by
  have e1 : h.firstSymmetry * (h.m * h.firstSymmetry) = h.m := by
    rw [← mul_assoc, ← h.left_symmetry.eq, mul_assoc, hm]
  have e2 : h.m * h.firstSymmetry * h.firstSymmetry = h.m := by rw [mul_assoc, hm]
  rw [e1, e2]

theorem anticommutator_second :
    h.secondSymmetry * (h.n * h.secondSymmetry) + h.n * h.secondSymmetry * h.secondSymmetry =
      h.n + h.n := by
  have e1 : h.secondSymmetry * (h.n * h.secondSymmetry) = h.n := by
    rw [← mul_assoc, ← h.right_symmetry_second.eq, mul_assoc, h.second_symmetry_square]
  have e2 : h.n * h.secondSymmetry * h.secondSymmetry = h.n := by
    rw [mul_assoc, h.second_symmetry_square]
  rw [e1, e2]

theorem commutator_first :
    h.firstSymmetry * (h.n * h.secondSymmetry) = h.n * h.secondSymmetry * h.firstSymmetry := by
  rw [← mul_assoc, ← h.right_symmetry.eq, mul_assoc, h.symmetry_commutator, ← mul_assoc]

theorem commutator_second :
    h.secondSymmetry * (h.m * h.firstSymmetry) - h.m * h.firstSymmetry * h.secondSymmetry =
      (h.secondSymmetry * h.firstSymmetry - h.firstSymmetry * h.secondSymmetry) * h.m := by
  have e1 : h.secondSymmetry * (h.m * h.firstSymmetry) =
      h.secondSymmetry * h.firstSymmetry * h.m := by rw [h.left_symmetry.eq, mul_assoc]
  have e2 : h.m * h.firstSymmetry * h.secondSymmetry =
      h.firstSymmetry * h.secondSymmetry * h.m := by
    rw [mul_assoc, (h.left_symmetry.mul_right h.left_symmetry_second).eq]
  rw [e1, e2, sub_mul]

variable [Algebra ℂ Q] [StarModule ℂ Q]

def operator : Q := h.m * (2 * h.p - 1) + Complex.I • (h.n * (2 * h.s - 1))

theorem star_operator :
    star h.operator = h.m * (2 * star h.p - 1) - Complex.I • (h.n * (2 * h.s - 1)) := by
  have cm : (2 * star h.p - 1) * h.m = h.m * (2 * star h.p - 1) :=
    (((Commute.ofNat_right h.m 2).mul_right
      (commute_star h.left_adjoint h.left_first)).sub_right (Commute.one_right _)).eq.symm
  have cn : (2 * star h.s - 1) * h.n = h.n * (2 * h.s - 1) := by
    have c : h.n * (2 * star h.s - 1) = h.n * (2 * h.s - 1) := by
      have d : h.n * (2 * star h.s) = h.n * (2 * h.s) := by
        rw [← mul_assoc, (Commute.ofNat_right h.n 2).eq, mul_assoc, h.second_adjoint, ← mul_assoc,
          ← (Commute.ofNat_right h.n 2).eq, mul_assoc]
      rw [mul_sub, mul_sub, d]
    rw [← c]
    exact (((Commute.ofNat_right h.n 2).mul_right
      (commute_star h.right_adjoint h.right_second)).sub_right (Commute.one_right _)).eq.symm
  have t1 : star (2 * h.p - 1) = 2 * star h.p - 1 := by
    rw [star_sub, star_mul, star_one, star_ofNat, (Commute.ofNat_right (star h.p) 2).eq]
  have t2 : star (2 * h.s - 1) = 2 * star h.s - 1 := by
    rw [star_sub, star_mul, star_one, star_ofNat, (Commute.ofNat_right (star h.s) 2).eq]
  rw [operator, star_add, star_smul, star_mul, star_mul, h.left_adjoint, h.right_adjoint, t1, t2,
    cm, cn, Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg]

theorem real_part : (2⁻¹ : ℂ) • (h.operator + star h.operator) = h.m * h.firstSymmetry := by
  have e : h.m * (2 * h.p - 1) + h.m * (2 * star h.p - 1) =
      (2 : ℂ) • (h.m * h.firstSymmetry) := by
    rw [firstSymmetry, two_smul, ← mul_add, ← mul_add]
    refine congrArg (h.m * ·) ?_
    rw [two_mul, two_mul]
    abel
  rw [h.star_operator, operator,
    show h.m * (2 * h.p - 1) + Complex.I • (h.n * (2 * h.s - 1)) +
        (h.m * (2 * star h.p - 1) - Complex.I • (h.n * (2 * h.s - 1))) =
      h.m * (2 * h.p - 1) + h.m * (2 * star h.p - 1) by abel,
    e, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]

theorem imaginary_part :
    (-(Complex.I * 2⁻¹) : ℂ) • (h.operator - star h.operator) = h.n * h.secondSymmetry := by
  have e : h.m * (2 * star h.p - 1) = h.m * (2 * h.p - 1) := by
    have d : h.m * (2 * star h.p) = h.m * (2 * h.p) := by
      rw [← mul_assoc, (Commute.ofNat_right h.m 2).eq, mul_assoc, h.first_adjoint, ← mul_assoc,
        ← (Commute.ofNat_right h.m 2).eq, mul_assoc]
    rw [mul_sub, mul_sub, d]
  have c : (-(Complex.I * 2⁻¹) : ℂ) * (Complex.I + Complex.I) = 1 := by
    linear_combination (-1 : ℂ) * Complex.I_sq
  rw [h.star_operator, operator, e,
    show h.m * (2 * h.p - 1) + Complex.I • (h.n * (2 * h.s - 1)) -
        (h.m * (2 * h.p - 1) - Complex.I • (h.n * (2 * h.s - 1))) =
      (Complex.I + Complex.I) • (h.n * (2 * h.s - 1)) by rw [add_smul]; abel,
    smul_smul, c, one_smul, h.second_reduce]

end CalkinElements

end Bost.Asymptotic
