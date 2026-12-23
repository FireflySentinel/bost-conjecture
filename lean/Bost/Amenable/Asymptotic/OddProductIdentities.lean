module

public import Bost.Amenable.Asymptotic.OddProductPositivity
public import Bost.Amenable.Asymptotic.OddProductExists

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction CStarAlgebra

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G} (E : HilbertObj B)
  (π : A.alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable)

local instance oddIdentitiesCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "D" => E.module.hilbert.adjointable
local notation "W" => E.suspension.suspension.module.hilbert.adjointable

theorem oddProduct_identities {Q : Type*} [CStarAlgebra Q] [PartialOrder Q]
    [StarOrderedRing Q] (q : W →⋆ₐ[ℂ] Q) (hqs : Function.Surjective q)
    (hq0 : ∀ z : W, z.val ∈ E.suspension.suspension.module.hilbert.compactOperators → q z = 0)
    {R T M N P S : D} {α β : W} (h : OddProductInput E π R T M N)
    (hw : SelectedWeights E.suspension.suspension.module (squareRepresentation E π)
      (annihilatedSet E R T) (commutingSet E R T M N) α β)
    (hC : CalkinRelations E π M N R T P S) :
    OddProductIdentities (q α) (q β) (q (outerField E R)) (q (innerField E T))
      (q (doubleField E (M * R))) (q (doubleField E (N * T))) (q (outerSine E))
      (q (innerSine E)) (q (outerCosine E)) (q (innerCosine E)) (q (innerPlain E M))
      (q (innerPlain E N)) := by
  have hzero {z w : W} (e : (z - w).val ∈ E.suspension.suspension.module.hilbert.compactOperators) :
      q z = q w := by
    have h0 := hq0 _ e
    rwa [map_sub, sub_eq_zero] at h0
  have hcentral {V : W} (hV : ∀ Z : W, Commute V Z) (w : Q) : Commute (q V) w := by
    obtain ⟨Z, rfl⟩ := hqs w
    exact (hV Z).map q
  obtain ⟨αs, hαs⟩ := hw.positive_left
  obtain ⟨βs, hβs⟩ := hw.positive_right
  have hαa : star α = α := by rw [hαs, star_mul, star_star]
  have hβa : star β = β := by rw [hβs, star_mul, star_star]
  have hXs : star (outerField E R) = outerField E R := star_outerField E h.source.adjoint
  have hTr : star (innerField E T) = innerField E T := star_innerField E h.operator_star
  have hos (Z : W) : Commute (outerSine E) Z := biHom_outerScalar_commute E sineWeight Z
  have his (Z : W) : Commute (innerSine E) Z := biHom_innerScalar_commute E sineWeight Z
  have hoc (Z : W) : Commute (outerCosine E) Z :=
    biHom_outerScalar_commute E cosineWeight.toBCF Z
  have hic (Z : W) : Commute (innerCosine E) Z :=
    biHom_innerScalar_commute E cosineWeight.toBCF Z
  have hfield (V : W) (hV : V ∈ commutingSet E R T M N) :
      Commute (q α) (q V) ∧ Commute (q β) (q V) := by
    refine ⟨?_, ?_⟩
    · have h0 := hzero (hw.central_left V hV)
      rwa [map_mul, map_mul] at h0
    · have h0 := hzero (hw.central_right V hV)
      rwa [map_mul, map_mul] at h0
  have hXsC := hfield _ (Or.inl rfl)
  have hTrC := hfield _ (Or.inr (Or.inl rfl))
  have hyC := hfield _ (Or.inr (Or.inr (Or.inl rfl)))
  have hzC := hfield _ (Or.inr (Or.inr (Or.inr rfl)))
  have hkill (f : A.susp.alg.carrier) : q α * q (squareRepresentation E π f) = 0 := by
    rw [← map_mul]
    exact hq0 _ (hw.kills f)
  have hkill' (f : A.susp.alg.carrier) : q (squareRepresentation E π f) * q α = 0 := by
    have h0 := congrArg star (hkill (star f))
    simp only [star_mul, star_zero, ← map_star, star_star, hαa] at h0
    exact h0
  have hann (z : W) (hz : z ∈ annihilatedSet E R T) : q β * q z = 0 := by
    rw [← map_mul]
    exact hq0 _ (hw.annihilates z hz)
  have hsquareFirst : q α * (q (outerField E R) * q (outerField E R)) =
      q α * (q (outerCosine E) * q (outerCosine E)) := by
    obtain ⟨a, ha⟩ := h.source.square
    obtain ⟨f, hf⟩ := outerField_square_representation E π ha
    have h0 := hkill f
    rw [← hf, map_sub, mul_sub, sub_eq_zero, map_mul, map_mul] at h0
    exact h0
  have hsquareSecond : q β * (q (innerField E T) * q (innerField E T)) =
      q β * (q (innerCosine E) * q (innerCosine E)) := by
    have h0 := hann _ (Or.inl (Or.inl rfl))
    have e : annihilatedSquare E T =
        innerField E T * innerField E T - innerCosine E * innerCosine E := by
      refine (map_sub (biHom E) _ _).trans ?_
      exact congrArg₂ (· - ·) (map_mul (biHom E) _ _) (map_mul (biHom E) _ _)
    rw [e, map_sub, mul_sub, sub_eq_zero, map_mul, map_mul] at h0
    exact h0
  have hannihilated : q β * (q (outerField E R) * q (innerField E T)) =
      q β * (q (innerField E T) * q (outerField E R)) := by
    have h0 := hann _ (Or.inl (Or.inr rfl))
    have e : annihilatedCommutator E R T =
        outerField E R * innerField E T - innerField E T * outerField E R := by
      refine (map_sub (biHom E) _ _).trans ?_
      exact congrArg₂ (· - ·) (map_mul (biHom E) _ _) (map_mul (biHom E) _ _)
    rw [e, map_sub, mul_sub, sub_eq_zero, map_mul, map_mul] at h0
    exact h0
  have hkilled {Z : D} (hZ : Z.val ∈ E.module.hilbert.compactOperators) (V : W) :
      q (V * doubleField E Z) = 0 :=
    hq0 _ (E.suspension.suspension.module.hilbert.adjointable_mul_mem_compact V
      (doubleField_mem_compact E hZ))
  have hfirst : q (outerField E R) * q (doubleField E (M * R)) +
      q (doubleField E (M * R)) * q (outerField E R) =
        2 * (q (outerCosine E) * q (outerCosine E) * q (innerPlain E M)) := by
    have h0 := hkilled hC.anticommutator_left (outerCosine E)
    rw [← anticommutator_first_identity, map_sub, sub_eq_zero] at h0
    simp only [map_add, map_mul] at h0
    rw [h0, two_mul]
  have hsecond : q (innerField E T) * q (doubleField E (N * T)) +
      q (doubleField E (N * T)) * q (innerField E T) =
        2 * (q (outerCosine E) * q (innerCosine E) * q (innerPlain E N)) := by
    have h0 := hkilled hC.anticommutator_right (innerCosine E)
    rw [← anticommutator_second_identity, map_sub, sub_eq_zero] at h0
    simp only [map_add, map_mul] at h0
    rw [h0, two_mul]
  have hthird : q (outerField E R) * q (doubleField E (N * T)) =
      q (doubleField E (N * T)) * q (outerField E R) := by
    have h0 := hkilled hC.commutator_left (outerCosine E)
    rw [← commutator_first_identity, map_sub, sub_eq_zero] at h0
    simp only [map_mul] at h0
    exact h0
  have hfourth : q (innerField E T) * q (doubleField E (M * R)) -
      q (doubleField E (M * R)) * q (innerField E T) =
        (q (innerField E T) * q (outerField E R) - q (outerField E R) * q (innerField E T)) *
          q (innerPlain E M) := by
    have h0 := hkilled hC.commutator_right (innerCosine E)
    rw [← commutator_second_identity, map_sub, sub_eq_zero] at h0
    simp only [map_sub, map_mul] at h0
    exact h0
  have hsum : α * α + β * β = 1 := hw.square
  exact
    { outer_central := hcentral hoc
      inner_central := hcentral hic
      outer_sine_central := hcentral hos
      inner_sine_central := hcentral his
      weights := hw.commute.map q
      weight_square := by rw [← map_mul, ← map_mul, ← map_add, hsum, map_one]
      left_first := hXsC.1
      left_second := hTrC.1
      left_third := hyC.1
      left_fourth := hzC.1
      right_first := hXsC.2
      right_second := hTrC.2
      right_third := hyC.2
      right_fourth := hzC.2
      square_first := hsquareFirst
      square_second := hsquareSecond
      annihilated := hannihilated
      outer_circle := by
        rw [← map_mul q, ← map_mul q, ← map_add q]
        exact (congrArg q (outer_circle E)).trans (map_one q)
      inner_circle := by
        rw [← map_mul q, ← map_mul q, ← map_add q]
        exact (congrArg q (inner_circle E)).trans (map_one q)
      anticommutator_first := hfirst
      anticommutator_second := hsecond
      commutator_first := hthird
      commutator_second := hfourth }

end Bost.Asymptotic
