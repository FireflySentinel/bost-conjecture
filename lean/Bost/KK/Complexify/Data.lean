module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

noncomputable section

namespace Bost.KK.Complexify

open Complex

variable (B : Type*) [NonUnitalNormedRing B] [StarRing B] [NormedSpace ℝ B]
  (B' : Type*) [NonUnitalCStarAlgebra B']

structure CplxData where
  j : B →+ B'
  re : B' →+ B
  im : B' →+ B
  j_smul (r : ℝ) (b : B) : j (r • b) = (r : ℂ) • j b
  j_mul (a b : B) : j (a * b) = j a * j b
  j_star (a : B) : j (star a) = star (j a)
  re_mk (a b : B) : re (j a + I • j b) = a
  im_mk (a b : B) : im (j a + I • j b) = b
  mk_re_im (z : B') : j (re z) + I • j (im z) = z
  norm_j (a : B) : ‖j a‖ = ‖a‖
  norm_conj (z : B') : ‖j (re z) - I • j (im z)‖ = ‖z‖

namespace CplxData

variable {B B'} (D : CplxData B B')

theorem ext_iff' {z w : B'} : z = w ↔ D.re z = D.re w ∧ D.im z = D.im w := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    rw [← D.mk_re_im z, ← D.mk_re_im w, h₁, h₂]

theorem ext' {z w : B'} (h₁ : D.re z = D.re w) (h₂ : D.im z = D.im w) : z = w :=
  D.ext_iff'.mpr ⟨h₁, h₂⟩

@[simp] theorem re_j (a : B) : D.re (D.j a) = a := by
  simpa using D.re_mk a 0

@[simp] theorem im_j (a : B) : D.im (D.j a) = 0 := by
  simpa using D.im_mk a 0

@[simp] theorem re_I_j (b : B) : D.re (I • D.j b) = 0 := by
  simpa using D.re_mk 0 b

@[simp] theorem im_I_j (b : B) : D.im (I • D.j b) = b := by
  simpa using D.im_mk 0 b

theorem mk_mul_mk (a b c d : B) :
    (D.j a + I • D.j b) * (D.j c + I • D.j d) =
      D.j (a * c - b * d) + I • D.j (a * d + b * c) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, I_mul_I, ← D.j_mul,
    map_sub, map_add, neg_smul, one_smul, smul_add]
  abel

theorem re_mul (z w : B') : D.re (z * w) = D.re z * D.re w - D.im z * D.im w := by
  conv_lhs => rw [← D.mk_re_im z, ← D.mk_re_im w, D.mk_mul_mk, D.re_mk]

theorem im_mul (z w : B') : D.im (z * w) = D.re z * D.im w + D.im z * D.re w := by
  conv_lhs => rw [← D.mk_re_im z, ← D.mk_re_im w, D.mk_mul_mk, D.im_mk]

theorem star_mk (a b : B) : star (D.j a + I • D.j b) = D.j (star a) + I • D.j (-star b) := by
  rw [star_add, star_smul, ← D.j_star, ← D.j_star, map_neg, smul_neg, ← neg_smul]
  congr 2
  simp

theorem re_star (z : B') : D.re (star z) = star (D.re z) := by
  conv_lhs => rw [← D.mk_re_im z, D.star_mk, D.re_mk]

theorem im_star (z : B') : D.im (star z) = -star (D.im z) := by
  conv_lhs => rw [← D.mk_re_im z, D.star_mk, D.im_mk]

theorem smul_j (c : ℂ) (a : B) : c • D.j a = D.j (c.re • a) + I • D.j (c.im • a) := by
  rw [D.j_smul, D.j_smul, smul_smul, ← add_smul]
  congr 1
  apply Complex.ext <;> simp

theorem smul_I_j (c : ℂ) (b : B) : c • (I • D.j b) = -D.j (c.im • b) + I • D.j (c.re • b) := by
  rw [smul_smul, D.j_smul, D.j_smul, smul_smul, ← neg_smul, ← add_smul]
  congr 1
  apply Complex.ext <;> simp

theorem smul_mk (c : ℂ) (a b : B) :
    c • (D.j a + I • D.j b) = D.j (c.re • a - c.im • b) + I • D.j (c.re • b + c.im • a) := by
  rw [smul_add, D.smul_j, D.smul_I_j, map_sub, map_add, smul_add]
  abel

theorem re_smul (c : ℂ) (z : B') : D.re (c • z) = c.re • D.re z - c.im • D.im z := by
  conv_lhs => rw [← D.mk_re_im z, D.smul_mk, D.re_mk]

theorem im_smul (c : ℂ) (z : B') : D.im (c • z) = c.re • D.im z + c.im • D.re z := by
  conv_lhs => rw [← D.mk_re_im z, D.smul_mk, D.im_mk]

def conj (z : B') : B' := D.j (D.re z) - I • D.j (D.im z)

theorem conj_eq_mk (z : B') : D.conj z = D.j (D.re z) + I • D.j (-D.im z) := by
  rw [conj, map_neg, smul_neg, sub_eq_add_neg]

@[simp] theorem re_conj (z : B') : D.re (D.conj z) = D.re z := by
  rw [D.conj_eq_mk, D.re_mk]

@[simp] theorem im_conj (z : B') : D.im (D.conj z) = -D.im z := by
  rw [D.conj_eq_mk, D.im_mk]

@[simp] theorem conj_conj (z : B') : D.conj (D.conj z) = z :=
  D.ext' (by simp) (by simp)

theorem conj_add (z w : B') : D.conj (z + w) = D.conj z + D.conj w :=
  D.ext' (by simp [map_add]) (by simp [map_add]; abel)

theorem conj_neg (z : B') : D.conj (-z) = -D.conj z :=
  D.ext' (by simp [map_neg]) (by simp [map_neg])

theorem conj_sub (z w : B') : D.conj (z - w) = D.conj z - D.conj w := by
  rw [sub_eq_add_neg, D.conj_add, D.conj_neg, ← sub_eq_add_neg]

theorem conj_zero : D.conj 0 = 0 :=
  D.ext' (by simp) (by simp)

theorem conj_mul (z w : B') : D.conj (z * w) = D.conj z * D.conj w :=
  D.ext' (by simp [D.re_mul]) (by simp [D.im_mul]; abel)

theorem conj_star (z : B') : D.conj (star z) = star (D.conj z) :=
  D.ext' (by simp [D.re_star]) (by simp [D.im_star])

theorem conj_j (a : B) : D.conj (D.j a) = D.j a :=
  D.ext' (by simp) (by simp)

theorem norm_conj_eq (z : B') : ‖D.conj z‖ = ‖z‖ := D.norm_conj z

theorem add_conj (z : B') : z + D.conj z = (2 : ℂ) • D.j (D.re z) := by
  have h := D.mk_re_im z
  calc z + D.conj z = (D.j (D.re z) + I • D.j (D.im z)) + (D.j (D.re z) - I • D.j (D.im z)) := by
        rw [h]
        rfl
    _ = _ := by
        rw [two_smul]
        abel

theorem j_star_mul_self (c : B) : D.j (star c * c) = star (D.j c) * D.j c := by
  rw [D.j_mul, D.j_star]

section Order

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

theorem conj_nonneg {z : B'} (hz : 0 ≤ z) : 0 ≤ D.conj z := by
  obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hz
  rw [D.conj_mul, D.conj_star]
  exact star_mul_self_nonneg _

theorem j_nonneg_of_eq {a : B} {c : B} (h : a = star c * c) : 0 ≤ D.j a := by
  rw [h, D.j_star_mul_self]
  exact star_mul_self_nonneg _

theorem eq_zero_of_cube {N : B'} (hN : IsSelfAdjoint N) (h : N * N * N = 0) : N = 0 := by
  have h4 : star (N * N) * (N * N) = 0 := by
    rw [star_mul, hN.star_eq, ← mul_assoc, h, zero_mul]
  have hn : ‖N * N‖ = 0 := by
    have := CStarRing.norm_star_mul_self (x := N * N)
    rw [h4, norm_zero] at this
    exact (mul_self_eq_zero.mp this.symm)
  have hn' : ‖N‖ * ‖N‖ = 0 := by
    have := CStarRing.norm_star_mul_self (x := N)
    rw [hN.star_eq, hn] at this
    exact this.symm
  exact norm_eq_zero.mp (mul_self_eq_zero.mp hn')

theorem nonneg_of_conj {h : B'} (hh : IsSelfAdjoint h)
    (H : ∀ n : B', 0 ≤ star n * h * n + D.conj (star n * h * n)) : 0 ≤ h := by
  let N := h⁻
  have hN0 : 0 ≤ N := CFC.negPart_nonneg h
  have hNs : IsSelfAdjoint N := hN0.isSelfAdjoint
  have hpn : h⁺ * N = 0 := CFC.posPart_mul_negPart h
  have hnp : N * h⁺ = 0 := by
    have := congrArg star hpn
    rwa [star_mul, hNs.star_eq, (CFC.posPart_nonneg h).isSelfAdjoint.star_eq, star_zero] at this
  have hNhN : star N * h * N = -(N * N * N) := by
    rw [hNs.star_eq]
    conv_lhs => rw [← CFC.posPart_sub_negPart h hh]
    rw [mul_sub, sub_mul, hnp, zero_mul, zero_sub]
  have H' := H N
  rw [hNhN, D.conj_neg, ← neg_add, neg_nonneg] at H'
  have hc : D.conj (N * N * N) = star (D.conj N) * D.conj N * D.conj N := by
    rw [D.conj_mul, D.conj_mul, ← D.conj_star, hNs.star_eq]
  have hcube : 0 ≤ N * N * N := by
    have := star_left_conjugate_nonneg hN0 N
    rwa [hNs.star_eq] at this
  have hσ : 0 ≤ D.conj (N * N * N) := by
    rw [hc]
    exact star_left_conjugate_nonneg (D.conj_nonneg hN0) _
  have hzero : N * N * N = 0 :=
    le_antisymm ((le_add_of_nonneg_right hσ).trans H') hcube
  have hN : N = 0 := eq_zero_of_cube hNs hzero
  exact (CFC.negPart_eq_zero_iff h hh).mp hN

end Order

end CplxData

end Bost.KK.Complexify
