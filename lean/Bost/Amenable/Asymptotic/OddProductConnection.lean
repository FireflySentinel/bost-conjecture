module

public import Bost.Amenable.Asymptotic.OddProductCompactness
public import Bost.Amenable.Asymptotic.OddProductConnectionValue
public import Bost.Amenable.Asymptotic.OddProductLifting
public import Bost.Amenable.Asymptotic.OddProductSymmetries
public import Bost.Amenable.Asymptotic.OddProductInner

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap Matrix
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Suspension Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension

universe u v

set_option Elab.async false
set_option quotPrecheck false

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G}
  (x : OddCycle (Obj.unit (G := G) : Obj.{u} ℂ G) A) (y : OddCycle A B)
  (κ : x.target.module.hilbert.V ≃L[ℂ] A.alg.carrier)

local instance oddCoefficientAConn : Fact (IsCStar ℂ A.alg.carrier) := ⟨A.admissible.2.1⟩
local instance oddCoefficientBConn : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "E" => y.target
local notation "π" => y.representation
local notation "M" => y.target.module.hilbert
local notation "Mx" => x.target.module.hilbert
local notation "W" => squareModule y.target
local notation "Z" => cliffordModule y.target
local notation "Vx" => C₀(openCube 1, (sumModule x.target.module.hilbert x.target.module.hilbert).V)
local notation "Vy" => C₀(openCube 1, C₀(openCube 1,
  (sumModule y.target.module.hilbert y.target.module.hilbert).V))
local notation "Uc" => oddUnitary

variable [IsTopologicalGroup G]

local notation "x'" => (OddCycle.suspensionCycle x)
local notation "y'" => (Bost.KK.Suspension.suspCycle B.susp.admissible.2.1 1
  (OddCycle.suspensionCycle y))

theorem oddProduct_connection {R : (M).adjointable} (hR : Lifts E π x κ x.symmetry R)
    (α β : (W).adjointable)
    (hα : ∀ f : C₀(openCube 1, A.alg.carrier), (α * oddPhi y f).val ∈ (W).compactOperators)
    (hβ : ∀ f : C₀(openCube 1, A.alg.carrier),
      (β * oddPhi y f - oddPhi y f).val ∈ (W).compactOperators) (e : Vx) :
    (show (y').E.hilbert.V →L[ℂ] (Z).V from oddProductMap x y κ e).comp (y').operator.val -
        (oddOperator y R α β).val.comp (show (y').E.hilbert.V →L[ℂ] (Z).V from
          oddProductMap x y κ ((x').grading.val e)) ∈
      (y').E.hilbert.mixedCompactOperators (Z) := by
  have hm (p : CliffordIndex) (b : Fin 2) (K : (W).adjointable)
      (hK : K.val ∈ (W).compactOperators) :
      ((cliffordSlots E).ins p).comp (K.val.comp (targetPr y b)) ∈
        (E).double.suspension.suspension.module.hilbert.mixedCompactOperators (Z) :=
    target_mem_mixedCompact y p b hK
  have hD (p q : CliffordIndex) : ((cliffordSlots E).ins p).comp (oddDifference x y κ R α β e q) ∈
      (E).double.suspension.suspension.module.hilbert.mixedCompactOperators (Z) := by
    rw [oddDifference, comp_sub, comp_add, comp_smul, comp_smul, comp_add, comp_smul]
    exact sub_mem (add_mem (hm _ _ _ (oddProduct_compact_two y β hβ _))
        (Submodule.smul_mem _ _ (hm _ _ _ (oddProduct_compact_three y β hβ _))))
      (Submodule.smul_mem _ _ (add_mem (hm _ _ _ (oddProduct_compact_zero x y κ hR α hα _))
        (Submodule.smul_mem _ _ (hm _ _ _ (oddProduct_compact_one y α hα _)))))
  let Op : Vy →L[ℂ] Vy := (y').operator.val
  have key : (show Vy →L[ℂ] (Z).V from oddProductMap x y κ e).comp Op -
      (oddOperator y R α β).val.comp (show Vy →L[ℂ] (Z).V from oddProductMap x y κ ((x').grading.val e)) =
      slotSum (N := (E).double.suspension.suspension.module.hilbert) (cliffordSlots E) oddUnitary
        (oddDifference x y κ R α β e) :=
    ContinuousLinearMap.ext fun η => (oddConnection_value x y κ R α β e ((x').grading.val e)
      (fun a => kappaPr_grading x κ a e) η (Op η) (fun b => targetPr_operator y b η)).trans
      (slotSum_apply (N := (E).double.suspension.suspension.module.hilbert) (cliffordSlots E)
        oddUnitary (oddDifference x y κ R α β e) η).symm
  have h : (show Vy →L[ℂ] (Z).V from oddProductMap x y κ e).comp Op -
      (oddOperator y R α β).val.comp (show Vy →L[ℂ] (Z).V from oddProductMap x y κ ((x').grading.val e)) ∈
      (E).double.suspension.suspension.module.hilbert.mixedCompactOperators (Z) := by
    rw [key]
    exact slotSum_mem _ _ _ hD
  exact h

end Bost.Asymptotic
