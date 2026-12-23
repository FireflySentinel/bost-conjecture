module

public import Bost.Amenable.Asymptotic.OddProductAdmissible
public import Bost.Amenable.Asymptotic.OddProductConditions
public import Bost.Amenable.Asymptotic.OddProductLiftPositive
public import Bost.Amenable.Asymptotic.OddProductTransfer

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] {A B : Obj.{u} ℂ G} (x : OddCycle (Obj.unit (G := G)) A)
  (y : OddCycle A B) (κ : x.target.module.hilbert.V ≃L[ℂ] A.alg.carrier)

local instance oddKasparovCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem suspendedTarget_selfAdjoint :
    star (Bost.KK.Suspension.suspCycle B.susp.admissible.2.1 1
        (OddCycle.suspensionCycle y)).operator =
      (Bost.KK.Suspension.suspCycle B.susp.admissible.2.1 1
        (OddCycle.suspensionCycle y)).operator := by
  have : Fact (IsCStar ℂ B.susp.alg.carrier) := ⟨B.susp.admissible.2.1⟩
  have h : star (OddCycle.suspensionCycle y).operator = (OddCycle.suspensionCycle y).operator :=
    suspendedOperator_selfAdjoint y.toSymmetric
  exact (map_star (Bost.KK.Suspension.constHom B.susp.admissible.2.1
    (OddCycle.suspensionCycle y).E.hilbert (openCube 1))
    (OddCycle.suspensionCycle y).operator).symm.trans (congrArg _ h)

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem oddProduct_isKasparovProduct (F : y.target.module.hilbert.adjointable)
    (hF : ScalarFredholm y.target F) (hx : SelfIdentification x κ)
    {P0 M N : y.target.module.hilbert.adjointable}
    (hP : Lifts y.target y.representation x κ x.operator P0)
    (h : OddProductInput y.target y.representation (P0 + star P0 - 1) y.symmetry M N)
    {α β : (squareModule y.target).adjointable}
    (hw : SelectedWeights y.target.suspension.suspension.module
      (squareRepresentation y.target y.representation)
      (annihilatedSet y.target (P0 + star P0 - 1) y.symmetry)
      (commutingSet y.target (P0 + star P0 - 1) y.symmetry M N) α β)
    (Y : Fin 4 → (squareModule y.target).adjointable)
    (hX : OddProductCoefficients y.target α
      (cycleCoefficient y.target α β (P0 + star P0 - 1) y.symmetry) Y
      (liftCoefficient y.target (P0 + star P0 - 1))) :
    KasparovCycle.IsKasparovProduct (OddCycle.suspensionCycle x).toKasparovCycle
      (Bost.KK.Suspension.suspCycle B.susp.admissible.2.1 1
        (OddCycle.suspensionCycle y)).toKasparovCycle
      (productCycle y.target F hF α
        (cycleCoefficient y.target α β (P0 + star P0 - 1) y.symmetry) Y
        (liftCoefficient y.target (P0 + star P0 - 1)) hX).toKasparovCycle := by
  obtain ⟨T, hinner, hdense, hrep, hgrade, hact, hconn, hlift⟩ :=
    exists_oddProductMap x y κ (star F) (hF.adjoint y.target) hx hP h hw
  obtain ⟨e, he⟩ := lift_anticommutator_mem y.target α hw.positive_left _ _ _ hX
  let c := (weightCycle y.target (star F) (hF.adjoint y.target)).suspensionCycle.toKasparovCycle
  let Φ : c.Operator := ⟨productOperator y.target F hF
    (cycleCoefficient y.target α β (P0 + star P0 - 1) y.symmetry),
    productCycle_admissible y.target F hF α _ Y (liftCoefficient y.target (P0 + star P0 - 1)) hX⟩
  have hr : ∀ a, c.representation a =
      (Obj.unitDown (G := G) a : ℂ) • ContinuousLinearMap.id ℂ c.E.hilbert.V := fun a =>
    targetCycle_representation_scalar y.target F hF a
  let P : c.E.hilbert.adjointable := (show c.E.hilbert.adjointable from
    (cliffordSlots y.target).clifford (liftCoefficient y.target (P0 + star P0 - 1)))
  let d : c.E.hilbert.V →L[ℂ] c.E.hilbert.V := ((cliffordSlots y.target).lift e).val
  let d' : c.E.hilbert.V →L[ℂ] c.E.hilbert.V := ((cliffordSlots y.target).lift (star e)).val
  have hd : (cliffordModule y.target).IsAdjoint ((cliffordSlots y.target).lift e).val
      ((cliffordSlots y.target).lift (star e)).val := by
    have h0 := (cliffordSlots y.target).matMap_isAdjoint (Matrix.diagonal fun _ => e)
    rw [Matrix.diagonal_conjTranspose] at h0
    exact h0
  have hd' : c.E.hilbert.IsAdjoint d d' := hd
  have hS : P.val * Φ.val.val + Φ.val.val * P.val - d' * d ∈ c.E.hilbert.compactOperators := by
    have h0 : ((cliffordSlots y.target).clifford (liftCoefficient y.target (P0 + star P0 - 1)) *
          (cliffordSlots y.target).clifford
            (cycleCoefficient y.target α β (P0 + star P0 - 1) y.symmetry) +
        (cliffordSlots y.target).clifford
            (cycleCoefficient y.target α β (P0 + star P0 - 1) y.symmetry) *
          (cliffordSlots y.target).clifford
            (liftCoefficient y.target (P0 + star P0 - 1))).val -
        ((cliffordSlots y.target).lift (star e) * (cliffordSlots y.target).lift e).val ∈
        (cliffordModule y.target).compactOperators := by
      rw [← map_mul]
      exact he
    exact h0
  exact isKasparovProduct_ofOperator (c := c) Φ
    (suspendedOperator_selfAdjoint x.toSymmetric) (suspendedTarget_selfAdjoint y)
    ((cliffordSlots y.target).clifford_star _ hX.adjoint) T hinner hdense hrep hgrade hact hconn
    P hlift (positive_of_adjoint c (fun a => (Obj.unitDown (G := G) a : ℂ)) hr
      (fun a => map_star (Obj.unitDown (G := G)) a) _ d d' hd' hS)

end Bost.Asymptotic
