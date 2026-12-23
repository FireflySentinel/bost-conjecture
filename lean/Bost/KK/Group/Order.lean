module

public import Bost.KK.RealCStar

@[expose] public section

noncomputable section

namespace Bost.KK.Group

open Bost.Statement

section Sq

variable {B : Type*} [Mul B] [Star B]

def IsSq (a : B) : Prop := ∃ c : B, a = star c * c

theorem isSq_star_mul_self (c : B) : IsSq (star c * c) := ⟨c, rfl⟩

end Sq

section Smul

variable (𝕜 : Type) [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

theorem IsSq.smul {x : B} (hx : IsSq x) {r : ℝ} (hr : 0 ≤ r) : IsSq (((r : ℝ) : 𝕜) • x) := by
  obtain ⟨c, rfl⟩ := hx
  refine ⟨((Real.sqrt r : ℝ) : 𝕜) • c, ?_⟩
  rw [star_smul, smul_mul_smul_comm, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul,
    Real.mul_self_sqrt hr]

end Smul

variable (𝕜 : Type) [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)]

include 𝕜

theorem IsSq.add {a b : B} (ha : IsSq a) (hb : IsSq b) : IsSq (a + b) :=
  RealCStar.IsPos.add (Fact.out : IsCStar 𝕜 B) ha hb

theorem IsSq.norm_le {a b : B} (ha : IsSq a) (hb : IsSq (b - a)) : ‖a‖ ≤ ‖b‖ :=
  RealCStar.IsPos.norm_le (Fact.out : IsCStar 𝕜 B) ha hb

theorem IsSq.conj_le {a : B} (ha : IsSq a) (c : B) :
    IsSq (((‖a‖ : ℝ) : 𝕜) • (star c * c) - star c * a * c) :=
  RealCStar.IsPos.conj_le (Fact.out : IsCStar 𝕜 B) ha c

theorem exists_continuous_sqrt {J : Type*} [TopologicalSpace J] [CompactSpace J] (f : C(J, B))
    (hf : ∀ t, IsSq (f t)) : IsSq f :=
  RealCStar.isPos_continuousMap_of_forall (Fact.out : IsCStar 𝕜 B) f hf

theorem IsSq.norm_le_add {a b : B} (ha : IsSq a) (hb : IsSq b) : ‖a‖ ≤ ‖a + b‖ :=
  IsSq.norm_le 𝕜 ha (by rwa [add_sub_cancel_left])

theorem IsSq.eq_zero_of_add {a b : B} (ha : IsSq a) (hb : IsSq b) (h : a + b = 0) : a = 0 :=
  norm_eq_zero.mp (le_antisymm ((ha.norm_le_add 𝕜 hb).trans_eq (by rw [h, norm_zero]))
    (norm_nonneg a))

theorem norm_sq_le_of_isSq {V : Type*} [AddCommGroup V] (inner : V → V → B) (right : B → V → V)
    (hsub_left : ∀ x y z, inner (x - y) z = inner x z - inner y z)
    (hsub_right : ∀ x y z, inner x (y - z) = inner x y - inner x z)
    (hright_left : ∀ b x y, inner (right b x) y = star b * inner x y)
    (hright_right : ∀ b x y, inner x (right b y) = inner x y * b)
    (hstar : ∀ x y, star (inner x y) = inner y x)
    (hpos : ∀ x, IsSq (inner x x)) (z w : V) :
    ‖inner z w‖ ^ 2 ≤ ‖inner z z‖ * ‖inner w w‖ := by
  have key : ∀ t : ℝ, 0 ≤ t → IsSq (inner w w -
      (((2 * t - t ^ 2 * ‖inner z z‖ : ℝ) : 𝕜) • (star (inner z w) * inner z w))) := by
    intro t ht
    have hX := hpos (right (((t : ℝ) : 𝕜) • inner z w) z - w)
    have hY := (IsSq.conj_le 𝕜 (hpos z) (inner z w)).smul 𝕜 (sq_nonneg t)
    have hsum := IsSq.add 𝕜 hX hY
    convert hsum using 1
    rw [hsub_left, hsub_right, hsub_right, hright_left, hright_left, hright_right, hright_right,
      ← hstar z w]
    simp only [star_smul, RCLike.star_def, RCLike.conj_ofReal, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_smul, mul_assoc]
    push_cast
    module
  have hmain : ∀ t : ℝ, 0 ≤ t → 0 ≤ 2 * t - t ^ 2 * ‖inner z z‖ →
      (2 * t - t ^ 2 * ‖inner z z‖) * ‖inner z w‖ ^ 2 ≤ ‖inner w w‖ := by
    intro t ht hs
    have h := IsSq.norm_le 𝕜 ((isSq_star_mul_self (inner z w)).smul 𝕜 hs) (key t ht)
    rwa [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hs, CStarRing.norm_star_mul_self,
      ← pow_two] at h
  by_cases hp0 : ‖inner z z‖ = 0
  · rw [hp0, zero_mul]
    by_contra hlt
    have hlt' : 0 < ‖inner z w‖ ^ 2 := lt_of_not_ge hlt
    have hne : ‖inner z w‖ ^ 2 ≠ 0 := hlt'.ne'
    have hne1 : ‖inner z w‖ ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    have h := hmain ((‖inner w w‖ + 1) / (2 * ‖inner z w‖ ^ 2)) (by positivity)
      (by rw [hp0, mul_zero, sub_zero]; positivity)
    rw [hp0, mul_zero, sub_zero] at h
    have he : 2 * ((‖inner w w‖ + 1) / (2 * ‖inner z w‖ ^ 2)) * ‖inner z w‖ ^ 2 =
        ‖inner w w‖ + 1 := by
      field_simp
    linarith
  · have hpos' : 0 < ‖inner z z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
    have he : 2 * (1 / ‖inner z z‖) - (1 / ‖inner z z‖) ^ 2 * ‖inner z z‖ = 1 / ‖inner z z‖ := by
      field_simp
      ring
    have h := hmain (1 / ‖inner z z‖) (by positivity) (by rw [he]; positivity)
    rw [he, one_div, inv_mul_le_iff₀ hpos'] at h
    exact h

end Bost.KK.Group
