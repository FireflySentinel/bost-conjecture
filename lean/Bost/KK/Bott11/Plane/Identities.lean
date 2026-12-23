module

public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

namespace Bost.KK.Bott11.Plane

theorem cross_identity {R : Type*} [Ring R] (x a b s : R) (hs : s * s = 1) (ha : s * a = a * s)
    (hb : s * b = -(b * s)) (hab : a * b = b * a) (hx : x = a ∨ x = -a) :
    (-x + b * s) * (x + b * s) = -(a * a) - b * b := by
  have h₁ : b * s * (b * s) = -(b * b) := by
    rw [mul_assoc, ← mul_assoc s, hb, neg_mul, mul_assoc, hs, mul_one, mul_neg]
  have h₂ : a * (b * s) = b * s * a := by
    rw [mul_assoc b, ha, ← mul_assoc, ← mul_assoc, hab]
  have h₃ : x * (b * s) = b * s * x := by
    obtain rfl | rfl := hx
    · exact h₂
    · rw [neg_mul, mul_neg, h₂]
  have h₄ : x * x = a * a := by
    obtain rfl | rfl := hx
    · rfl
    · rw [neg_mul_neg]
  rw [add_mul, mul_add, mul_add, neg_mul, neg_mul, h₁, h₃, h₄]
  abel

theorem even_identity {R : Type*} [Ring R] (x b s m : R) (hm : s * m = m * s) :
    (x + b * s) * m - m * (x + b * s) = (x * m - m * x) + (b * m - m * b) * s := by
  rw [add_mul, mul_add, mul_assoc b, hm, ← mul_assoc, ← mul_assoc, sub_mul]
  abel

theorem odd_identity {R : Type*} [Ring R] (x b s m : R) (hs : s * s = 1) (hm : s * m = -(m * s))
    (hx : s * x = x * s) (hb : s * b = -(b * s)) :
    (x + b * s) * (m * s) - m * s * (x + b * s) = (x * m - m * x) * s - (b * m - m * b) := by
  have h₁ : b * s * (m * s) = -(b * m) := by
    rw [mul_assoc, ← mul_assoc s, hm, neg_mul, mul_assoc, hs, mul_one, mul_neg]
  have h₂ : m * s * (b * s) = -(m * b) := by
    rw [mul_assoc, ← mul_assoc s, hb, neg_mul, mul_assoc, hs, mul_one, mul_neg]
  have h₃ : m * s * x = m * x * s := by
    rw [mul_assoc, hx, ← mul_assoc]
  rw [add_mul, mul_add, h₁, h₂, h₃, ← mul_assoc, sub_mul]
  abel

theorem pair_identity {R : Type*} [Ring R] (e o e' o' s : R) (hs : s * s = 1) (he : s * e' = e' * s)
    (ho : s * o' = -(o' * s)) :
    (e + o * s) * (e' + o' * s) = e * e' - o * o' + (e * o' + o * e') * s := by
  have h₃ : o * s * e' = o * e' * s := by
    rw [mul_assoc, he, ← mul_assoc]
  have h₄ : o * s * (o' * s) = -(o * o') := by
    rw [mul_assoc, ← mul_assoc s, ho, neg_mul, mul_assoc, hs, mul_one, mul_neg]
  rw [add_mul, mul_add, mul_add, h₃, h₄, add_mul, ← mul_assoc e o']
  abel

theorem move_identity {R : Type*} [Ring R] (a b c d : R) (h₁ : a * b = c * a) (h₂ : a * d = d * a) :
    a * (b * d) = c * d * a := by
  rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]

theorem pass_identity {R : Type*} [Ring R] (p c q r : R) (h : c * q = q * c) (hm : p * q = r) :
    p * c * q = r * c := by
  rw [mul_assoc, h, ← mul_assoc, hm]

theorem commutator_identity {R : Type*} [Ring R] (f p c : R) (h : f * c = c * f) :
    f * (p * c) - p * c * f = (f * p - p * f) * c := by
  rw [sub_mul, ← mul_assoc, mul_assoc p, ← h, ← mul_assoc]

theorem add_commutator_mem {R S : Type*} [Ring R] [SetLike S R] [AddMemClass S R] (K : S)
    (f p q : R) (hp : f * p - p * f ∈ K) (hq : f * q - q * f ∈ K) :
    f * (p + q) - (p + q) * f ∈ K := by
  have h : f * (p + q) - (p + q) * f = (f * p - p * f) + (f * q - q * f) := by
    rw [mul_add, add_mul]
    abel
  rw [h]
  exact add_mem hp hq

theorem half_commutator_mem {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] (K : Submodule ℝ (E →L[ℝ] E))
    (f p : E →L[ℝ] E) (h : f * (p + p) - (p + p) * f ∈ K) : f * p - p * f ∈ K := by
  have e : f * p - p * f = (2 : ℝ)⁻¹ • (f * (p + p) - (p + p) * f) := by
    have e' : f * (p + p) - (p + p) * f = (2 : ℝ) • (f * p - p * f) := by
      rw [mul_add, add_mul, two_smul]
      abel
    rw [e', inv_smul_smul₀ two_ne_zero]
  rw [e]
  exact K.smul_mem _ h

theorem commute_identity {R : Type*} [Ring R] (g p c : R) (h₁ : g * p = p * g) (h₂ : g * c = c * g) :
    g * (p * c) = p * c * g := by
  rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]

theorem commute_sum_identity {R : Type*} [Ring R] (g x y s : R) (hx : g * x = x * g)
    (hy : g * y = y * g) (hs : g * s = s * g) : g * (x + y * s) = (x + y * s) * g := by
  rw [mul_add, add_mul, hx, ← mul_assoc, hy, mul_assoc, hs, ← mul_assoc]

theorem square_identity' {R : Type*} [Ring R] (f p : R) :
    (f * f - 1) * p = -(p * (1 - f * f)) + f * (f * p - p * f) + (f * p - p * f) * f := by
  noncomm_ring

end Bost.KK.Bott11.Plane
