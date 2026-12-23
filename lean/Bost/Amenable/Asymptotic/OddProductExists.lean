module

public import Bost.Amenable.Asymptotic.OddProductSelection

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G} (E : HilbertObj B)
  (π : A.alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable)

local instance oddExistsCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "D" => E.module.hilbert.adjointable
local notation "W" => E.suspension.suspension.module.hilbert.adjointable

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]

theorem exists_oddWeights {R T M N : D} (h : OddProductInput E π R T M N) :
    ∃ α β : W, SelectedWeights E.suspension.suspension.module (squareRepresentation E π)
      (annihilatedSet E R T) (commutingSet E R T M N) α β := by
  have : A.susp.alg.action.StronglyContinuous := A.susp.continuous
  have : SeparableSpace A.susp.alg.carrier := A.susp.admissible.2.2
  have htrans : Continuous fun g : G => E.module.translate g T - T :=
    h.operator_continuous.sub continuous_const
  have hsep : IsSeparable (annihilatedSet E R T) :=
    (Set.toFinite _).isSeparable.union (isSeparable_range (continuous_innerField E htrans))
  have hcont : ∀ z ∈ annihilatedSet E R T,
      z ∈ E.suspension.suspension.module.normContinuousEndomorphisms := by
    rintro z ((rfl | rfl) | ⟨g, rfl⟩)
    · exact (continuous_annihilatedSquare E h.operator_continuous).congr fun g =>
        (translate_annihilatedSquare E g T).symm
    · exact (continuous_annihilatedCommutator E h.source.continuous h.operator_continuous).congr
        fun g => (translate_annihilatedCommutator E g R T).symm
    · have e (k : G) : E.module.translate k (E.module.translate g T - T) =
          E.module.translate (k * g) T - E.module.translate k T := by
        have h1 : E.module.translate k (E.module.translate g T - T) =
            E.module.translate k (E.module.translate g T) - E.module.translate k T :=
          map_sub (multiplierAction E.module k) _ _
        have h2 : E.module.translate (k * g) T =
            E.module.translate k (E.module.translate g T) :=
          DFunLike.congr_fun (map_mul (multiplierAction E.module).toMonoidHom k g) T
        rw [h1, h2]
      have hc : Continuous fun k : G => innerField E
          (E.module.translate (k * g) T - E.module.translate k T) :=
        continuous_innerField E
          ((h.operator_continuous.comp (continuous_mul_const g)).sub h.operator_continuous)
      exact hc.congr fun k => ((translate_innerField E k _).trans
        (congrArg (innerField E) (e k))).symm
  have hsq (a : A.alg.carrier) : (π a * (T * T - 1)).val ∈ E.module.hilbert.compactOperators :=
    representation_mul_mem_compact E π (by rw [star_sub, star_mul, star_one, h.operator_star]) a
      (h.operator_square (star a))
  have hcomm (a : A.alg.carrier) : (π a * (R * T - T * R)).val ∈
      E.module.hilbert.compactOperators := by
    obtain ⟨ρ, hρ⟩ := h.source.left
    have hb : π a * R = π (star (ρ (star a))) := by
      rw [map_star, ← hρ, star_mul, h.source.adjoint, map_star, star_star]
    have e : π a * (R * T - T * R) =
        (π (star (ρ (star a))) * T - T * π (star (ρ (star a)))) - (π a * T - T * π a) * R := by
      rw [← hb]
      noncomm_ring
    rw [e]
    exact E.module.hilbert.compactOperators.sub_mem (h.operator_commutator _)
      (E.module.hilbert.mul_adjointable_mem_compact R (h.operator_commutator a))
  have hshift (g : G) (a : A.alg.carrier) : (π a * (E.module.translate g T - T)).val ∈
      E.module.hilbert.compactOperators := by
    refine representation_mul_mem_compact E π ?_ a (h.operator_translate g (star a))
    have h1 : star (E.module.translate g T) = E.module.translate g T := by
      refine (IsometricAction.PreservesStar.map_star (α := multiplierAction E.module) g T).symm.trans
        ?_
      rw [h.operator_star]
      rfl
    rw [star_sub, h.operator_star, h1]
  have hφ : ∀ f, ∀ z ∈ annihilatedSet E R T, (squareRepresentation E π f * z).val ∈
      E.suspension.suspension.module.hilbert.compactOperators := by
    intro f z hz
    rcases hz with (rfl | rfl) | ⟨g, rfl⟩
    · exact representation_mul_annihilatedSquare E π T f hsq
    · exact representation_mul_annihilatedCommutator E π R T f hcomm
    · exact representation_mul_annihilatedTranslate E π T g f (hshift g)
  refine exists_selectedWeights E.suspension.suspension.module A.susp.alg.action
    (squareRepresentation E π)
    (translate_squareRepresentation E π h.essential.equivariant) _ (commutingSet E R T M N) hsep
    ⟨_, Or.inl (Or.inl rfl)⟩ hcont hφ (by
      unfold commutingSet
      exact Set.toFinite _) ⟨_, Or.inl rfl⟩ ?_ ?_
  · rintro x (rfl | rfl | rfl | rfl)
    · exact (continuous_outerField E h.source.continuous).congr fun g =>
        (translate_outerField E g R).symm
    · exact (continuous_innerField E h.operator_continuous).congr fun g =>
        (translate_innerField E g T).symm
    · exact (continuous_doubleField E (h.left_continuous.mul h.source.continuous)).congr fun g =>
        ((translate_doubleField E g (M * R)).trans
          (congrArg (doubleField E) (map_mul (multiplierAction E.module g) M R))).symm
    · exact (continuous_doubleField E
        (h.right_continuous.mul h.operator_continuous)).congr fun g =>
        ((translate_doubleField E g (N * T)).trans
          (congrArg (doubleField E) (map_mul (multiplierAction E.module g) N T))).symm
  · rintro x (rfl | rfl | rfl | rfl)
    · obtain ⟨ρ, hρ⟩ := h.source.left
      refine Or.inl ⟨fun f => ?_, 0, ?_⟩
      · obtain ⟨f', hf'⟩ := outerField_mul_representation E π R ρ hρ f
        exact ⟨f', hf'.symm⟩
      · rw [map_zero, star_outerField E h.source.adjoint, sub_self]
    · refine Or.inr fun f => commutator_mem_compact E π T (fun a => ?_) f
      have e : T * π a - π a * T = -(π a * T - T * π a) := (neg_sub _ _).symm
      rw [e]
      exact E.module.hilbert.compactOperators.neg_mem (h.operator_commutator a)
    · exact Or.inr fun f => doubleField_commutator_mem_compact E π _ h.left_representation f
    · exact Or.inr fun f => doubleField_commutator_mem_compact E π _ h.right_representation f

end Bost.Asymptotic
