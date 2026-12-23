module

public import Bost.Amenable.Asymptotic.OddProductPositivity
public import Bost.Amenable.Asymptotic.OddProductImages

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction CStarAlgebra

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G} (E : HilbertObj B)
  (π : A.alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable)

local instance oddPositiveCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "D" => E.module.hilbert.adjointable
local notation "W" => E.suspension.suspension.module.hilbert.adjointable

theorem oddProduct_positive {Q : Type*} [CStarAlgebra Q] [PartialOrder Q]
    [StarOrderedRing Q] (q : W →⋆ₐ[ℂ] Q) (hqs : Function.Surjective q)
    {R T M N P S : D} {α β : W}
    (hw : SelectedWeights E.suspension.suspension.module (squareRepresentation E π)
      (annihilatedSet E R T) (commutingSet E R T M N) α β)
    (I : OddProductIdentities (q α) (q β) (q (outerField E R)) (q (innerField E T))
      (q (doubleField E (M * R))) (q (doubleField E (N * T))) (q (outerSine E))
      (q (innerSine E)) (q (outerCosine E)) (q (innerCosine E)) (q (innerPlain E M))
      (q (innerPlain E N)))
    (hM : ∃ m, M = star m * m) (hN : ∃ n, N = star n * n)
    (hX : ∀ k, q (cycleCoefficient E α β R T k) =
      ![q α * q (outerField E R), q α * q (outerSine E), q β * q (innerField E T),
        q β * q (innerSine E)] k)
    (hY : ∀ k, q (targetCoefficient E (M * (2 * P - 1) + Complex.I • (N * (2 * S - 1))) k) =
      ![q (doubleField E (M * R)), q (outerSine E), q (doubleField E (N * T)),
        q (outerCosine E) * q (innerSine E)] k) :
    ∃ d : W, q (∑ k, (cycleCoefficient E α β R T k *
        targetCoefficient E (M * (2 * P - 1) + Complex.I • (N * (2 * S - 1))) k +
      targetCoefficient E (M * (2 * P - 1) + Complex.I • (N * (2 * S - 1))) k *
        cycleCoefficient E α β R T k)) = q (star d * d) := by
  obtain ⟨αs, hαs⟩ := hw.positive_left
  obtain ⟨βs, hβs⟩ := hw.positive_right
  have ha : 0 ≤ q α := by
    rw [hαs, map_mul, map_star]
    exact star_mul_self_nonneg _
  have hb : 0 ≤ q β := by
    rw [hβs, map_mul, map_star]
    exact star_mul_self_nonneg _
  have hsq {V : W} (hV : ∃ w : W, V = star w * w) : 0 ≤ q V := by
    obtain ⟨w, hw'⟩ := hV
    rw [hw', map_mul, map_star]
    exact star_mul_self_nonneg _
  have hcs : 0 ≤ q (outerCosine E) := hsq (exists_square_outerScalar E)
  have hcr : 0 ≤ q (innerCosine E) := by
    refine hsq ?_
    obtain ⟨w, hw'⟩ := exists_square_innerSymbol E (1 : D)
    refine ⟨w, Eq.trans (congrArg (biHom E) (BoundedContinuousFunction.ext fun _ =>
      BoundedContinuousFunction.ext fun r => ?_)) hw'⟩
    change cosineWeight r • (1 : D) = innerSymbol E (star 1 * 1) _ r
    rw [innerSymbol_apply, star_one, one_mul]
  have hm : 0 ≤ q (innerPlain E M) := by
    obtain ⟨m, e⟩ := hM
    rw [e]
    exact hsq (exists_square_innerSymbol E m)
  have hn : 0 ≤ q (innerPlain E N) := by
    obtain ⟨n, e⟩ := hN
    rw [e]
    exact hsq (exists_square_innerSymbol E n)
  have hsine {V : W} (hV : star V = V) : 0 ≤ q V * q V := by
    have h0 := star_mul_self_nonneg (q V)
    rwa [← map_star q, hV] at h0
  have hdouble (a w : Q) (e : Commute a (2 * w)) : Commute a w := by
    have h0 := e.eq
    rw [two_mul, mul_add, add_mul, ← two_smul ℂ (a * w), ← two_smul ℂ (w * a)] at h0
    exact smul_right_injective Q (two_ne_zero : (2 : ℂ) ≠ 0) h0
  have t1 : 0 ≤ q α * (q (outerCosine E) * q (outerCosine E) * q (innerPlain E M)) := by
    refine Commute.mul_nonneg ha (Commute.mul_nonneg
      (Commute.mul_nonneg hcs hcs (Commute.refl _)) hm
      ((I.outer_central _).mul_left (I.outer_central _))) ?_
    refine hdouble _ _ ?_
    rw [← I.anticommutator_first]
    exact ((I.left_first.mul_right I.left_third).add_right
      (I.left_third.mul_right I.left_first))
  have t2 : 0 ≤ q α * (q (outerSine E) * q (outerSine E)) :=
    Commute.mul_nonneg ha (hsine (outerSine_star E))
      ((I.outer_sine_central _).symm.mul_right (I.outer_sine_central _).symm)
  have t3 : 0 ≤ q β * (q (outerCosine E) * q (innerCosine E) * q (innerPlain E N)) := by
    refine Commute.mul_nonneg hb (Commute.mul_nonneg
      (Commute.mul_nonneg hcs hcr (I.outer_central _)) hn
      ((I.outer_central _).mul_left (I.inner_central _))) ?_
    refine hdouble _ _ ?_
    rw [← I.anticommutator_second]
    exact ((I.right_second.mul_right I.right_fourth).add_right
      (I.right_fourth.mul_right I.right_second))
  have t4 : 0 ≤ q β * (q (outerCosine E) * (q (innerSine E) * q (innerSine E))) :=
    Commute.mul_nonneg hb (Commute.mul_nonneg hcs (hsine (innerSine_star E))
        (I.outer_central _))
      ((I.outer_central _).symm.mul_right
        ((I.inner_sine_central _).symm.mul_right (I.inner_sine_central _).symm))
  have htwo {z : Q} (hz : 0 ≤ z) : 0 ≤ 2 * z := by
    rw [two_mul]
    exact add_nonneg hz hz
  have hS : 0 ≤ q (∑ k, (cycleCoefficient E α β R T k *
        targetCoefficient E (M * (2 * P - 1) + Complex.I • (N * (2 * S - 1))) k +
      targetCoefficient E (M * (2 * P - 1) + Complex.I • (N * (2 * S - 1))) k *
        cycleCoefficient E α β R T k)) := by
    simp only [map_sum, map_add, map_mul q, hX, hY]
    rw [I.target_anticommutator]
    exact add_nonneg (add_nonneg (add_nonneg (htwo t1) (htwo t2)) (htwo t3)) (htwo t4)
  obtain ⟨e, he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS
  obtain ⟨d, rfl⟩ := hqs e
  exact ⟨d, by rw [he, map_mul, map_star]⟩

end Bost.Asymptotic
