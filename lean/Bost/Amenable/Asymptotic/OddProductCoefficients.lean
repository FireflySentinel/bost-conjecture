module

public import Bost.Amenable.Asymptotic.OddProductPositivity
public import Bost.Amenable.Asymptotic.OddProductPositive
public import Bost.Analytic.KasparovCompactIdeal

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction CStarAlgebra

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G} (E : HilbertObj B)
  (π : A.alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable)

local instance oddCoefficientsCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "D" => E.module.hilbert.adjointable
local notation "W" => E.suspension.suspension.module.hilbert.adjointable

structure OddProductCoefficients (α : W) (X Y L : Fin 4 → W) : Prop where
  adjoint (k : Fin 4) : star (X k) = X k
  commute (k l : Fin 4) : k ≠ l →
    (X k * X l - X l * X k).val ∈ E.suspension.suspension.module.hilbert.compactOperators
  square : (∑ k, (X k * X k + X k * X k) - (1 + 1)).val ∈
    E.suspension.suspension.module.hilbert.compactOperators
  lift_commute (k l : Fin 4) : k ≠ l →
    (L k * X l - X l * L k).val ∈ E.suspension.suspension.module.hilbert.compactOperators
  lift_positive : (∑ k, (L k * X k + X k * L k) - (α + α)).val ∈
    E.suspension.suspension.module.hilbert.compactOperators
  target_commute (k l : Fin 4) : k ≠ l →
    (X k * Y l - Y l * X k).val ∈ E.suspension.suspension.module.hilbert.compactOperators
  target_positive : ∃ d : W, (∑ k, (X k * Y k + Y k * X k) - star d * d).val ∈
    E.suspension.suspension.module.hilbert.compactOperators
  translate (g : G) (k : Fin 4) :
    (E.suspension.suspension.module.translate g (X k) - X k).val ∈
      E.suspension.suspension.module.hilbert.compactOperators
  continuous (k : Fin 4) :
    Continuous fun g : G => E.suspension.suspension.module.translate g (X k)

theorem oddProductCoefficients_of_quotient {Q : Type*} [CStarAlgebra Q] [PartialOrder Q]
    [StarOrderedRing Q] (q : W →⋆ₐ[ℂ] Q) (hqs : Function.Surjective q)
    (hq0 : ∀ z : W, z.val ∈ E.suspension.suspension.module.hilbert.compactOperators → q z = 0)
    (hqC : ∀ z : W, q z = 0 → z.val ∈ E.suspension.suspension.module.hilbert.compactOperators)
    {R T M N P S : D} {α β : W} (h : OddProductInput E π R T M N)
    (hw : SelectedWeights E.suspension.suspension.module (squareRepresentation E π)
      (annihilatedSet E R T) (commutingSet E R T M N) α β)
    (hC : CalkinRelations E π M N R T P S) (hM : ∃ m, M = star m * m)
    (hN : ∃ n, N = star n * n) :
    OddProductCoefficients E α (cycleCoefficient E α β R T)
      (targetCoefficient E (M * (2 * P - 1) + Complex.I • (N * (2 * S - 1))))
      (liftCoefficient E R) := by
  have hmem {z w : W} (e : q z = q w) :
      (z - w).val ∈ E.suspension.suspension.module.hilbert.compactOperators :=
    hqC _ (by rw [map_sub, e, sub_self])
  have I := oddProduct_identities E π q hqs hq0 h hw hC
  obtain ⟨hX, hL, hY⟩ := oddProduct_images E π q hq0 hw hC
  obtain ⟨αs, hαs⟩ := hw.positive_left
  obtain ⟨βs, hβs⟩ := hw.positive_right
  have hαa : star α = α := by rw [hαs, star_mul, star_star]
  have hβa : star β = β := by rw [hβs, star_mul, star_star]
  have hXs : star (outerField E R) = outerField E R := star_outerField E h.source.adjoint
  have hTr : star (innerField E T) = innerField E T := star_innerField E h.operator_star
  have hos (Z : W) : Commute (outerSine E) Z := biHom_outerScalar_commute E sineWeight Z
  have his (Z : W) : Commute (innerSine E) Z := biHom_innerScalar_commute E sineWeight Z
  refine
    { adjoint := fun k => ?_
      commute := fun k l _ => hmem ?_
      square := hmem ?_
      lift_commute := fun k l hkl => hmem ?_
      lift_positive := hmem ?_
      target_commute := fun k l hkl => hmem ?_
      target_positive := ?_
      translate := fun g k => hmem (oddProduct_translate E π q hq0 h hw g k)
      continuous := continuous_cycleCoefficient E π h hw }
  · have hsum' (V Z : W) (hZ : star V = V) (hV : star Z = Z) :
        star ((2⁻¹ : ℂ) • (V * Z + Z * V)) = (2⁻¹ : ℂ) • (V * Z + Z * V) := by
      rw [star_smul, star_add, star_mul, star_mul, hZ, hV, add_comm, star_inv₀, star_ofNat]
    have hsine (V : W) (hV : star V = V) (Z : W) (hZ : star Z = Z) (c : Commute Z V) :
        star (V * Z) = V * Z := by
      rw [star_mul, hV, hZ, c.eq]
    fin_cases k
    · exact hsum' α (outerField E R) hαa hXs
    · exact hsine α hαa _ (outerSine_star E) (hos α)
    · exact hsum' β (innerField E T) hβa hTr
    · exact hsine β hβa _ (innerSine_star E) (his β)
  · rw [map_mul, map_mul, hX, hX]
    exact I.cycle_commute k l
  · simp only [map_sum, map_add, map_mul q, map_one, hX]
    rw [Finset.sum_add_distrib, I.cycle_square]
  · rw [map_mul, map_mul, hL, hX]
    exact I.lift_commute k l hkl
  · simp only [map_sum, map_add, map_mul q, hX, hL]
    rw [I.lift_anticommutator, two_mul]
  · rw [map_mul, map_mul, hX, hY]
    exact I.target_commute k l hkl
  · obtain ⟨d, hd⟩ := oddProduct_positive E π q hqs hw I hM hN hX hY
    exact ⟨d, hmem hd⟩
theorem oddProductCoefficients {R T M N P S : D} {α β : W} (h : OddProductInput E π R T M N)
    (hw : SelectedWeights E.suspension.suspension.module (squareRepresentation E π)
      (annihilatedSet E R T) (commutingSet E R T M N) α β)
    (hC : CalkinRelations E π M N R T P S) (hM : ∃ m, M = star m * m)
    (hN : ∃ n, N = star n * n) :
    OddProductCoefficients E α (cycleCoefficient E α β R T)
      (targetCoefficient E (M * (2 * P - 1) + Complex.I • (N * (2 * S - 1))))
      (liftCoefficient E R) := by
  let K := E.suspension.suspension.module.hilbert.compactClosedStarIdeal
  let : PartialOrder W := CStarAlgebra.spectralOrder _
  let : StarOrderedRing W := CStarAlgebra.spectralOrderedRing _
  have hK (z : W) : z ∈ K.ideal ↔
      z.val ∈ E.suspension.suspension.module.hilbert.compactOperators :=
    E.suspension.suspension.module.hilbert.mem_compactIdeal z
  exact oddProductCoefficients_of_quotient E π K.quotientStarHom K.quotientMap_surjective
    (fun z hz => K.quotientStarHom_eq_zero.mpr ((hK z).mpr hz))
    (fun z hz => (hK z).mp (K.quotientStarHom_eq_zero.mp hz)) h hw hC hM hN

end Bost.Asymptotic
