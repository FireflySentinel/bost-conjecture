module

public import Bost.Amenable.Asymptotic.OddProductCoefficients
public import Bost.Amenable.Asymptotic.OddProductScalar
public import Bost.Amenable.Asymptotic.OddProductLiftPositive
public import Bost.Amenable.Asymptotic.OddProductTransfer

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {B : Obj.{u} ℂ G}
  (E : HilbertObj B) (F : E.module.hilbert.adjointable) (h : ScalarFredholm E F)

local instance oddTargetPositiveCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem target_positive_anticommutator (α : (squareModule E).adjointable)
    (X L : Fin 4 → (squareModule E).adjointable)
    (hX : OddProductCoefficients E α X (targetCoefficient E F) L) :
    let c := (weightCycle E (star F) (h.adjoint E)).suspensionCycle.toKasparovCycle
    ∀ a, ∃ k ∈ c.E.hilbert.compactOperators,
      KasparovCycle.IsPositiveOperator (M := c.E.hilbert)
        (c.representation a *
          ((show c.E.hilbert.V →L[ℂ] c.E.hilbert.V from ((cliffordSlots E).clifford X).val) *
              c.operator.val +
            c.operator.val *
              (show c.E.hilbert.V →L[ℂ] c.E.hilbert.V from ((cliffordSlots E).clifford X).val)) *
          c.representation (star a) + k) := by
  intro c a
  obtain ⟨e, he⟩ := target_anticommutator_mem E α X (targetCoefficient E F) L hX
  have hr : ∀ a, c.representation a =
      (Obj.unitDown (G := G) a : ℂ) • ContinuousLinearMap.id ℂ c.E.hilbert.V := fun a =>
    targetCycle_representation_scalar E F h a
  let Q : c.E.hilbert.V →L[ℂ] c.E.hilbert.V := ((cliffordSlots E).clifford X).val
  let R : c.E.hilbert.V →L[ℂ] c.E.hilbert.V :=
    ((cliffordSlots E).clifford (targetCoefficient E F)).val
  let d : c.E.hilbert.V →L[ℂ] c.E.hilbert.V := ((cliffordSlots E).lift e).val
  let d' : c.E.hilbert.V →L[ℂ] c.E.hilbert.V := ((cliffordSlots E).lift (star e)).val
  have hd : (cliffordModule E).IsAdjoint ((cliffordSlots E).lift e).val
      ((cliffordSlots E).lift (star e)).val := by
    have h0 := (cliffordSlots E).matMap_isAdjoint (Matrix.diagonal fun _ => e)
    rw [Matrix.diagonal_conjTranspose] at h0
    exact h0
  have hd' : c.E.hilbert.IsAdjoint d d' := hd
  have hS : Q * R + R * Q - d' * d ∈ c.E.hilbert.compactOperators := by
    have h0 : ((cliffordSlots E).clifford X *
          (cliffordSlots E).clifford (targetCoefficient E F) +
        (cliffordSlots E).clifford (targetCoefficient E F) * (cliffordSlots E).clifford X).val -
        ((cliffordSlots E).lift (star e) * (cliffordSlots E).lift e).val ∈
        (cliffordModule E).compactOperators := by
      rw [← map_mul (cliffordSlots E).lift]
      exact he
    exact h0
  have hpos := positive_of_adjoint c (fun a => (Obj.unitDown (G := G) a : ℂ)) hr
    (fun a => map_star (Obj.unitDown (G := G)) a) _ d d' hd' hS a
  have hR : c.operator.val = R := congrArg Subtype.val (targetCycle_operator E F h)
  rw [← hR] at hpos
  exact hpos

end Bost.Asymptotic
