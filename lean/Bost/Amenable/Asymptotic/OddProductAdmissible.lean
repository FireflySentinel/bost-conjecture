module

public import Bost.Amenable.Asymptotic.OddProductCycle
public import Bost.Amenable.Asymptotic.OddProductScalar

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {B : Obj.{u} ℂ G}
  (E : HilbertObj B) (F : E.module.hilbert.adjointable) (h : ScalarFredholm E F)

local instance oddAdmissibleCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "W" => E.suspension.suspension.module.hilbert.adjointable
local notation "Ψ" => targetCycle E F h

variable (α : E.suspension.suspension.module.hilbert.adjointable)
  (X Y L : Fin 4 → E.suspension.suspension.module.hilbert.adjointable)
  (hX : OddProductCoefficients E α X Y L)

include hX in
theorem productCycle_translate (g : G) :
    (show (cliffordModule E).V →L[ℂ] (cliffordModule E).V from
        (targetCycle E F h).E.translateMap g ((cliffordSlots E).clifford X).val) -
      ((cliffordSlots E).clifford X).val ∈ (cliffordModule E).compactOperators := by
  rw [targetCycle_translate_val]
  have e : ((cliffordSlots E).clifford
        (fun k => E.suspension.suspension.module.translate g (X k))).val -
      ((cliffordSlots E).clifford X).val = ((cliffordSlots E).clifford
        (fun k => E.suspension.suspension.module.translate g (X k) - X k)).val :=
    congrArg Subtype.val (clifford_sub E _ _)
  rw [e]
  exact clifford_mem_compact E _ fun k => hX.translate g k

def productOperator (X : Fin 4 → E.suspension.suspension.module.hilbert.adjointable) :
    (targetCycle E F h).E.hilbert.adjointable :=
  (cliffordSlots E).clifford X

include hX in
theorem productCycle_admissible :
    (targetCycle E F h).toKasparovCycle.admissibleOperator (productOperator E F h X) := by
  refine admissibleOperator_of_scalar (targetCycle E F h).toKasparovCycle
    (fun a => (Obj.unitDown (G := G) a : ℂ)) (targetCycle_representation_eq E F h)
    (productOperator E F h X) ?_ (clifford_square_mem E X hX.commute hX.square)
    ((cliffordSlots E).clifford_star X hX.adjoint)
    (productCycle_translate E F h α X Y L hX)
  refine Eq.trans (congrArg (· * (cliffordSlots E).clifford X) (targetCycle_grading E F h)) ?_
  refine ((cliffordSlots E).clifford_grade X).trans ?_
  exact congrArg (fun z => -((cliffordSlots E).clifford X * z)) (targetCycle_grading E F h).symm

include hX in
theorem productCycle_continuous (a : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :
    Continuous fun g : G => ((targetCycle E F h).E.translateMap g (productOperator E F h X).val -
      (productOperator E F h X).val) * (targetCycle E F h).representation a := by
  have hv : Continuous fun g : G => (show (cliffordModule E).V →L[ℂ] (cliffordModule E).V from
      (targetCycle E F h).E.translateMap g ((cliffordSlots E).clifford X).val) := by
    simp only [targetCycle_translate_val]
    exact continuous_subtype_val.comp (continuous_clifford E hX.continuous)
  have hv' : Continuous fun g : G =>
      (targetCycle E F h).E.translateMap g (productOperator E F h X).val := hv
  exact (hv'.sub continuous_const).mul continuous_const

def productCycle (α : E.suspension.suspension.module.hilbert.adjointable)
    (X Y L : Fin 4 → E.suspension.suspension.module.hilbert.adjointable)
    (hX : OddProductCoefficients E α X Y L) :
    (Obj.unit (G := G) : Obj.{u} ℂ G).Cycle B.susp.susp :=
  Uniqueness.withOperator (targetCycle E F h)
    ⟨productOperator E F h X, productCycle_admissible E F h α X Y L hX⟩
    (productCycle_continuous E F h α X Y L hX)

end Bost.Asymptotic
