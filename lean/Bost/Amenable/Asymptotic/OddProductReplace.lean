module

public import Bost.Amenable.Asymptotic.OddProductTargetPositive
public import Bost.Amenable.Asymptotic.OddProductAdmissible

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] {B : Obj.{u} ℂ G}
  (E : HilbertObj B) (F : E.module.hilbert.adjointable) (h : ScalarFredholm E F)

local instance oddReplaceCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

private theorem cls_withOperator_of_positive {X Y : Obj.{u} ℂ G} [Fact (IsCStar ℂ X.alg.carrier)]
    [Fact (IsCStar ℂ Y.alg.carrier)] (t : X.Cycle Y) (P : t.toKasparovCycle.Operator)
    (hP : ∀ a, Continuous fun g : G => (t.E.translateMap g P.val.val - P.val.val) * t.representation a)
    (hsa : star (Uniqueness.withOperator t P hP).operator = (Uniqueness.withOperator t P hP).operator)
    (ht : star t.operator = t.operator) (Q : t.E.hilbert.V →L[ℂ] t.E.hilbert.V) (hQ : P.val.val = Q)
    (hpos : ∀ a, ∃ k ∈ t.E.hilbert.compactOperators, KasparovCycle.IsPositiveOperator (M := t.E.hilbert)
      (t.representation a * (Q * t.operator.val + t.operator.val * Q) * t.representation (star a) + k)) :
    cls (Uniqueness.withOperator t P hP) = cls t := by
  subst hQ
  exact Uniqueness.cl_eq_of_positiveAnticommutator (Uniqueness.withOperator t P hP) hsa
    ⟨t.operator, t.operator_odd, t.compact_commutator, t.compact_square, t.compact_adjoint,
      t.compact_equivariance⟩
    t.continuous_equivariance_defect ht hpos

theorem cls_productCycle (α : (squareModule E).adjointable)
    (X L : Fin 4 → (squareModule E).adjointable)
    (hX : OddProductCoefficients E α X (targetCoefficient E F) L) :
    cls (productCycle E F h α X (targetCoefficient E F) L hX) =
      cls (weightCycle E (star F) (h.adjoint E)).suspensionCycle := by
  have : Fact (IsCStar ℂ (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :=
    ⟨(Obj.unit (G := G) : Obj.{u} ℂ G).admissible.2.1⟩
  have : Fact (IsCStar ℂ B.susp.susp.alg.carrier) := ⟨B.susp.susp.admissible.2.1⟩
  have hsa : star (productCycle E F h α X (targetCoefficient E F) L hX).operator =
      (productCycle E F h α X (targetCoefficient E F) L hX).operator :=
    (cliffordSlots E).clifford_star X hX.adjoint
  have hpos := target_positive_anticommutator E F h α X L hX
  have hadm := productCycle_admissible E F h α X (targetCoefficient E F) L hX
  have hP := productCycle_continuous E F h α X (targetCoefficient E F) L hX
  unfold targetCycle productOperator at hadm hP
  unfold productCycle targetCycle productOperator at hsa
  exact cls_withOperator_of_positive (weightCycle E (star F) (h.adjoint E)).suspensionCycle
    ⟨(cliffordSlots E).clifford X, hadm⟩ hP hsa (suspendedOperator_selfAdjoint _) _ rfl hpos

end Bost.Asymptotic
