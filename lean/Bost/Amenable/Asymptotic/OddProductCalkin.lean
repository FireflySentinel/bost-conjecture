module

public import Bost.Amenable.Asymptotic.OddProductSource
public import Bost.Amenable.Asymptotic.OddProductSymbols
public import Bost.Amenable.Asymptotic.ProductLift
public import Bost.Amenable.Asymptotic.ModuleAction
public import Bost.Analytic.KasparovCompactIdeal
public import Bost.Analytic.ClosedStarIdealQuotient

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap
open scoped CStarAlgebra

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal OAI.Pureness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G} (E : HilbertObj B)
  (π : A.alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable)

local instance oddCalkinCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "D" => E.module.hilbert.adjointable

theorem mem_compact_of_adjoint_mul {S T : D} (h : S.val ∈ E.module.hilbert.compactOperators)
    (e : T = star S) : T.val ∈ E.module.hilbert.compactOperators := by
  rw [e]
  exact KK.Uniqueness.star_val_mem_compact E.module.hilbert h

structure CalkinRelations (M N R T P Q : D) : Prop where
  anticommutator_left : (R * (M * R) + M * R * R - 2 • M).val ∈ E.module.hilbert.compactOperators
  anticommutator_right : (T * (N * T) + N * T * T - 2 • N).val ∈ E.module.hilbert.compactOperators
  commutator_left : (R * (N * T) - N * T * R).val ∈ E.module.hilbert.compactOperators
  commutator_right : (T * (M * R) - M * R * T - (T * R - R * T) * M).val ∈
    E.module.hilbert.compactOperators
  real_part : ((2⁻¹ : ℂ) • ((M * (2 * P - 1) + Complex.I • (N * (2 * Q - 1))) +
      star (M * (2 * P - 1) + Complex.I • (N * (2 * Q - 1)))) - M * R).val ∈
    E.module.hilbert.compactOperators
  imaginary_part : ((-(Complex.I * 2⁻¹) : ℂ) • ((M * (2 * P - 1) + Complex.I • (N * (2 * Q - 1))) -
      star (M * (2 * P - 1) + Complex.I • (N * (2 * Q - 1)))) - N * T).val ∈
    E.module.hilbert.compactOperators
  left_representation (a : A.alg.carrier) :
    (M * R * π a - π a * (M * R)).val ∈ E.module.hilbert.compactOperators
  right_representation (a : A.alg.carrier) :
    (N * T * π a - π a * (N * T)).val ∈ E.module.hilbert.compactOperators

theorem calkinRelations_of_quotient {Q₀ : Type*} [CStarAlgebra Q₀] [PartialOrder Q₀]
    [StarOrderedRing Q₀] (q : D →⋆ₐ[ℂ] Q₀)
    (hq0 : ∀ z : D, z.val ∈ E.module.hilbert.compactOperators → q z = 0)
    (hqC : ∀ z : D, q z = 0 → z.val ∈ E.module.hilbert.compactOperators) {M N P Q : D}
    (hd : ProductData (multiplierAction E.module)
      (fun z => z.val ∈ E.module.hilbert.compactOperators) M N P Q)
    (hM : ∀ a, (M * π a).val ∈ E.module.hilbert.compactOperators)
    (hR2 : ∃ a, (P + star P - 1) * (P + star P - 1) - 1 = π a)
    (hRl : ∀ a, ∃ b, (P + star P - 1) * π a = π b)
    (hT : ∀ a, (π a * (Q + star Q - 1) - (Q + star Q - 1) * π a).val ∈
      E.module.hilbert.compactOperators) :
    CalkinRelations E π M N (P + star P - 1) (Q + star Q - 1) P Q := by
  have hcomm {z w : D} (h : (z * w - w * z).val ∈ E.module.hilbert.compactOperators) :
      Commute (q z) (q w) := by
    change q z * q w = q w * q z
    rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact hq0 _ h
  have hsa {z : D} (h : ∃ b, z = star b * b) : star (q z) = q z := by
    obtain ⟨b, hb⟩ := h
    rw [hb, map_mul, map_star, star_mul, star_star]
  have hzero {z w v : D} (h : (z * (w - v)).val ∈ E.module.hilbert.compactOperators) :
      q z * q w = q z * q v := by
    have e := hq0 _ h
    rwa [map_mul, map_sub, mul_sub, sub_eq_zero] at e
  let c : CalkinElements Q₀ :=
    { m := q M
      n := q N
      p := q P
      s := q Q
      left_adjoint := hsa hd.positive_left
      right_adjoint := hsa hd.positive_right
      left_first := hcomm hd.commute_left_first
      left_second := hcomm hd.commute_left_second
      right_first := hcomm hd.commute_right_first
      right_second := hcomm hd.commute_right_second
      second_adjoint := by
        have e := hzero hd.adjoint_second
        rwa [map_star] at e
      first_adjoint := by
        have e := hzero hd.adjoint_first
        rwa [map_star] at e
      second_square := by
        have e := hzero hd.square_second
        rwa [map_mul] at e
      commutator := by
        have e := hzero hd.commutator
        rwa [map_mul, map_mul] at e }
  have hR : q (P + star P - 1) = c.firstSymmetry := by
    rw [map_sub, map_add, map_star, map_one]
    rfl
  have hS : q (Q + star Q - 1) = c.secondSymmetry := by
    rw [map_sub, map_add, map_star, map_one]
    rfl
  have mar (a : A.alg.carrier) : q M * q (π a) = 0 := by
    rw [← map_mul]
    exact hq0 _ (hM a)
  have arm (a : A.alg.carrier) : q (π a) * q M = 0 := by
    have h := congrArg star (mar (star a))
    rwa [star_mul, star_zero, hsa hd.positive_left, ← map_star, ← map_star π, star_star] at h
  have mr2 : c.m * (c.firstSymmetry * c.firstSymmetry) = c.m := by
    obtain ⟨a, ha⟩ := hR2
    have h := mar a
    rw [← ha, map_sub, map_mul, map_one, mul_sub, mul_one, sub_eq_zero, hR] at h
    exact h
  have hsquare : q N * q N = 1 - q M * q M := by
    rw [eq_sub_iff_add_eq, add_comm, ← map_mul, ← map_mul, ← map_add, hd.square, map_one]
  have nar (a : A.alg.carrier) : q N * q (π a) = q (π a) := by
    obtain ⟨b, hb⟩ := hd.positive_right
    have hnb : q N = star (q b) * q b := by rw [hb, map_mul, map_star]
    let z := q N * q (π a) - q (π a)
    have h1 : (1 + q N) * z = 0 := by
      have e : (1 + q N) * z = q N * q N * q (π a) - q (π a) := by
        simp only [z]
        noncomm_ring
      rw [e, hsquare, sub_mul, one_mul, mul_assoc, mar, mul_zero, sub_zero, sub_self]
    have h2 : star z * z + star (q b * z) * (q b * z) = 0 := by
      have e : star z * z + star (q b * z) * (q b * z) = star z * ((1 + q N) * z) := by
        rw [star_mul, hnb]
        noncomm_ring
      rw [e, h1, mul_zero]
    have h3 : star z * z = 0 :=
      le_antisymm (by
        rw [eq_neg_of_add_eq_zero_left h2]
        exact neg_nonpos.mpr (star_mul_self_nonneg _)) (star_mul_self_nonneg _)
    exact sub_eq_zero.mp (star_mul_self_eq_zero.mp h3)
  have arn (a : A.alg.carrier) : q (π a) * q N = q (π a) := by
    have h := congrArg star (nar (star a))
    rwa [star_mul, hsa hd.positive_right, ← map_star, ← map_star π, star_star] at h
  have hF : q (M * (2 * P - 1) + Complex.I • (N * (2 * Q - 1))) = c.operator := by
    simp only [map_add, map_smul, map_mul, map_sub, map_ofNat, map_one]
    rfl
  refine
    { anticommutator_left := hqC _ ?_
      anticommutator_right := hqC _ ?_
      commutator_left := hqC _ ?_
      commutator_right := hqC _ ?_
      real_part := hqC _ ?_
      imaginary_part := hqC _ ?_
      left_representation := fun a => hqC _ ?_
      right_representation := fun a => hqC _ ?_ }
  · simp only [map_sub, map_add, map_mul, map_nsmul, hR]
    exact sub_eq_zero.mpr ((c.anticommutator_first mr2).trans (two_nsmul _).symm)
  · simp only [map_sub, map_add, map_mul, map_nsmul, hS]
    exact sub_eq_zero.mpr (c.anticommutator_second.trans (two_nsmul _).symm)
  · simp only [map_sub, map_mul, hR, hS]
    exact sub_eq_zero.mpr c.commutator_first
  · simp only [map_sub, map_mul, hR, hS]
    exact sub_eq_zero.mpr c.commutator_second
  · rw [map_sub, map_smul, map_add, map_star, hF, map_mul, hR]
    exact sub_eq_zero.mpr c.real_part
  · rw [map_sub, map_smul, map_sub, map_star, hF, map_mul, hS]
    exact sub_eq_zero.mpr c.imaginary_part
  · obtain ⟨b, hb⟩ := hRl a
    have h1 : q (P + star P - 1) * q (π a) = q (π b) := by rw [← map_mul, hb]
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, mul_assoc, h1, mar, ← mul_assoc, arm,
      zero_mul, sub_self]
  · have e : q (Q + star Q - 1) * q (π a) = q (π a) * q (Q + star Q - 1) := by
      rw [← map_mul, ← map_mul, eq_comm, ← sub_eq_zero, ← map_sub]
      exact hq0 _ (hT a)
    have nt : q N * q (Q + star Q - 1) = q (Q + star Q - 1) * q N := by
      rw [hS]
      exact c.right_symmetry_second.eq
    have l : q N * q (Q + star Q - 1) * q (π a) = q (Q + star Q - 1) * q (π a) := by
      rw [nt, mul_assoc, nar]
    have r : q (π a) * (q N * q (Q + star Q - 1)) = q (π a) * q (Q + star Q - 1) := by
      rw [← mul_assoc, arn]
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, l, r, e, sub_self]

theorem calkinRelations {M N P Q : D}
    (hd : ProductData (multiplierAction E.module)
      (fun z => z.val ∈ E.module.hilbert.compactOperators) M N P Q)
    (hM : ∀ a, (M * π a).val ∈ E.module.hilbert.compactOperators)
    (hR2 : ∃ a, (P + star P - 1) * (P + star P - 1) - 1 = π a)
    (hRl : ∀ a, ∃ b, (P + star P - 1) * π a = π b)
    (hT : ∀ a, (π a * (Q + star Q - 1) - (Q + star Q - 1) * π a).val ∈
      E.module.hilbert.compactOperators) :
    CalkinRelations E π M N (P + star P - 1) (Q + star Q - 1) P Q := by
  let : PartialOrder D := CStarAlgebra.spectralOrder _
  let : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _
  let K := E.module.hilbert.compactClosedStarIdeal
  have hK (z : D) : z ∈ K.ideal ↔ z.val ∈ E.module.hilbert.compactOperators :=
    E.module.hilbert.mem_compactIdeal z
  exact calkinRelations_of_quotient E π K.quotientStarHom
    (fun z h => K.quotientStarHom_eq_zero.mpr ((hK z).mpr h))
    (fun z h => (hK z).mp (K.quotientStarHom_eq_zero.mp h)) hd hM hR2 hRl hT

end Bost.Asymptotic
