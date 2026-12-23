module

public import Bost.KK.Uniqueness
public import Definitions.KK.Relations

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Asymptotic

open Analytic

variable {G A B : Type*} [Group G] [NonUnitalNormedRing A] [StarRing A] [CStarRing A]
  [NormedSpace ℂ A] [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℂ B]
  [StarModule ℂ B] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  (c : KasparovCycle α β) (χ : A → ℂ)

omit [CStarRing A] in
theorem admissibleOperator_of_scalar
    (hrep : ∀ a, c.representation a = χ a • ContinuousLinearMap.id ℂ c.E.hilbert.V)
    (T : c.E.hilbert.adjointable) (hg : c.grading * T = -(T * c.grading))
    (hs : (T * T - 1).val ∈ c.E.hilbert.compactOperators) (hsa : star T = T)
    (ht : ∀ g, (c.E.translate g T - T).val ∈ c.E.hilbert.compactOperators) :
    c.admissibleOperator T := by
  have hright (S : c.E.hilbert.V →L[ℂ] c.E.hilbert.V) (a : A)
      (hS : S ∈ c.E.hilbert.compactOperators) :
      S * c.representation a ∈ c.E.hilbert.compactOperators := by
    have e : S * c.representation a = χ a • S := by
      rw [hrep]
      refine ContinuousLinearMap.ext fun z => ?_
      change S (χ a • z) = χ a • S z
      rw [map_smul]
    rw [e]
    exact c.E.hilbert.compactOperators.smul_mem _ hS
  refine ⟨hg, fun a => ?_, fun a => hright _ a hs, fun a => ?_, fun g a => hright _ a (ht g)⟩
  · have e : T.val * c.representation a - c.representation a * T.val = 0 := by
      rw [hrep]
      refine ContinuousLinearMap.ext fun z => ?_
      change T.val (χ a • z) - χ a • T.val z = 0
      rw [map_smul, sub_self]
    rw [e]
    exact Submodule.zero_mem _
  · have e : T.val - (star T).val = 0 := by rw [hsa, sub_self]
    rw [e, zero_mul]
    exact Submodule.zero_mem _

omit [CStarRing A] in
theorem positive_of_scalar
    (hrep : ∀ a, c.representation a = χ a • ContinuousLinearMap.id ℂ c.E.hilbert.V)
    (hχ : ∀ a, χ (star a) = star (χ a)) (S P : c.E.hilbert.V →L[ℂ] c.E.hilbert.V)
    (hP : KasparovCycle.IsPositiveOperator (M := c.E.hilbert) P)
    (hS : S - P ∈ c.E.hilbert.compactOperators) (a : A) :
    ∃ k ∈ c.E.hilbert.compactOperators, KasparovCycle.IsPositiveOperator (M := c.E.hilbert)
      (c.representation a * S * c.representation (star a) + k) := by
  let R : c.E.hilbert.V →L[ℂ] c.E.hilbert.V := χ a • ContinuousLinearMap.id ℂ c.E.hilbert.V
  let R' : c.E.hilbert.V →L[ℂ] c.E.hilbert.V :=
    star (χ a) • ContinuousLinearMap.id ℂ c.E.hilbert.V
  have hR : c.representation a = R := hrep a
  have hR' : c.representation (star a) = R' := by
    rw [hrep, hχ]
  refine ⟨R * (P - S) * R', ?_, ?_⟩
  · have h0 : P - S ∈ c.E.hilbert.compactOperators := by
      rw [← neg_sub]
      exact c.E.hilbert.compactOperators.neg_mem hS
    have e : R * (P - S) * R' = (χ a * star (χ a)) • (P - S) := by
      refine ContinuousLinearMap.ext fun z => ?_
      change χ a • (P - S) (star (χ a) • z) = (χ a * star (χ a)) • (P - S) z
      rw [map_smul, smul_smul]
    rw [e]
    exact c.E.hilbert.compactOperators.smul_mem _ h0
  · have e : c.representation a * S * c.representation (star a) + R * (P - S) * R' =
        R * P * R' := by
      rw [hR, hR', mul_sub, sub_mul, add_sub_cancel]
    rw [e]
    intro v
    obtain ⟨w, hw⟩ := hP (star (χ a) • v)
    refine ⟨w, ?_⟩
    rw [← hw]
    change c.E.hilbert.inner v (χ a • P (star (χ a) • v)) =
      c.E.hilbert.inner (star (χ a) • v) (P (star (χ a) • v))
    rw [c.E.hilbert.inner_smul, c.E.hilbert.inner_smul_left, star_star]

omit [CStarRing A] in
theorem positive_of_adjoint
    (hrep : ∀ a, c.representation a = χ a • ContinuousLinearMap.id ℂ c.E.hilbert.V)
    (hχ : ∀ a, χ (star a) = star (χ a)) (S d d' : c.E.hilbert.V →L[ℂ] c.E.hilbert.V)
    (hd : c.E.hilbert.IsAdjoint d d') (hS : S - d' * d ∈ c.E.hilbert.compactOperators) (a : A) :
    ∃ k ∈ c.E.hilbert.compactOperators, KasparovCycle.IsPositiveOperator (M := c.E.hilbert)
      (c.representation a * S * c.representation (star a) + k) := by
  refine positive_of_scalar c χ hrep hχ S (d' * d) (fun v => ?_) hS a
  obtain ⟨w, hw⟩ := c.E.hilbert.inner_positive (d v)
  refine ⟨w, ?_⟩
  rw [← hw]
  exact (hd v (d v)).symm

section Product

variable {G A B C : Type*} [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℂ A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℂ B] [StarModule ℂ B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace ℂ C] [StarModule ℂ C]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {x : KasparovCycle α β} {y : KasparovCycle β γ} {c : KasparovCycle α γ}

omit [CStarRing A] in
theorem isKasparovProduct_ofOperator (F : c.Operator) (hx : star x.operator = x.operator)
    (hy : star y.operator = y.operator) (hF : star F.val = F.val)
    (T : x.E.hilbert.V →L[ℂ] (y.E.hilbert.V →L[ℂ] c.E.hilbert.V))
    (hinner : ∀ e e' η η', c.E.hilbert.inner (T e η) (T e' η') =
      y.E.hilbert.inner η (y.representation (x.E.hilbert.inner e e') η'))
    (hdense : Dense (Submodule.span ℂ (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V =>
      T p.1 p.2) : Set c.E.hilbert.V))
    (hrep : ∀ a e η, c.representation a (T e η) = T (x.representation a e) η)
    (hgrade : ∀ e η, c.grading.val (T e η) = T (x.grading.val e) (y.grading.val η))
    (hact : ∀ g e η, c.E.act g (T e η) = T (x.E.act g e) (y.E.act g η))
    (hconn : ∀ e, (T e).comp y.operator.val - F.val.val.comp (T (x.grading.val e)) ∈
      y.E.hilbert.mixedCompactOperators c.E.hilbert)
    (P : c.E.hilbert.adjointable) (hlift : ∀ e η, P.val (T e η) = T (x.operator.val e) η)
    (hpos : ∀ a, ∃ k ∈ c.E.hilbert.compactOperators,
      KasparovCycle.IsPositiveOperator (M := c.E.hilbert)
        (c.representation a * (P.val * F.val.val + F.val.val * P.val) *
          c.representation (star a) + k)) :
    KasparovCycle.IsKasparovProduct x y (c.ofOperator F) :=
  ⟨hx, hy, hF, T, hinner, hdense, hrep, hgrade, hact, hconn, P, hlift, hpos⟩

end Product

end Bost.Asymptotic
