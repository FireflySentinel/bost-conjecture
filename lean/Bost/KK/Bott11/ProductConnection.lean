module

public import Bost.KK.Bott11.ProductCreation
public import Bost.KK.Bott11.ProductValueCompact
public import Bost.KK.Bott11.Osc.ConnectionFinal

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace Set
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence BottScalarCycle BottTensor Criterion.Universal

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

local notation "B₀" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := ℝ) (B := B₀)
local notation "H" => Plane.HS ℝ
local notation "K" => Osc.HZ
local notation "N" => HilbertTensor.hilb M H
local notation "P" => HilbertTensor.hilb M K
local notation "E" => bottHilbert X
local notation "W" => C₀(Plane.Euc, B₀)

local instance productConnectionFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance productConnectionStarN : StarRing (N).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable N

local instance productConnectionStarP : StarRing (P).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable P

local instance productConnectionStarE : StarRing (bottHilbert X).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (bottHilbert X)

attribute [local irreducible] rho flipOp diracValue

theorem bottCoord_grading (i : Fin 2) (e : (E).V) :
    bottCoord X i ((amp X gradingMatrix).val e) =
      (if i = 0 then (1 : ℝ) else -1) • bottCoord X i e := by
  rw [bottCoord_amp, Fin.sum_univ_two]
  fin_cases i <;> simp [gradingMatrix]

theorem connection_all (e : (E).V) :
    (creation X e).comp (diracOp X).val -
        (matrixAmp X K Osc.operator).val.comp (creation X ((amp X gradingMatrix).val e)) ∈
      (N).mixedCompactOperators (P) := by
  let ε : Fin 2 → ℝ := fun i => (-1) ^ (i : ℕ)
  have hε (i : Fin 2) : ε i * ε i = 1 := by
    fin_cases i <;> simp [ε]
  have hs (i : Fin 2) : (if i = 0 then (1 : ℝ) else -1) = ε i := by
    fin_cases i <;> simp [ε]
  let D : Fin 2 → (H →L[ℝ] K) := fun i =>
    (productInj i).comp (Plane.F ℝ) - ε i • Osc.operator.comp (productInj i)
  have hD (i : Fin 2) (φ : C₀(Plane.Euc, ℝ)) :
      IsCompactOperator ((D i).comp (Plane.rep ℝ φ.toBCF)) := by
    have h : (D i).comp (Plane.rep ℝ φ.toBCF) =
        -(ε i • ((Osc.operator.comp (productInj i) - ε i • (productInj i).comp (Plane.F ℝ)).comp
          (Plane.rep ℝ φ.toBCF))) := by
      simp only [D, sub_comp, smul_comp, smul_sub, smul_smul, hε, one_smul, neg_sub]
    rw [h]
    exact ((Osc.connection_scalar i φ).smul (ε i)).neg
  have hF : (diracOp X).val = (scalarAmpCLM' H B₀ M (Plane.F ℝ)).val := by rfl
  have key : (creation X e).comp (diracOp X).val -
      (matrixAmp X K Osc.operator).val.comp (creation X ((amp X gradingMatrix).val e)) =
      ∑ i : Fin 2, ((productAmpInj X i).comp
          (diracValue X (bottCoord X i e) * operatorValue X -
            operatorValue X * diracValue X (bottCoord X i e)) +
        (mixedAmp H K B₀ M (D i)).comp (diracValue X (bottCoord X i e))) := by
    have h1 (i : Fin 2) : (productAmpInj X i).comp (diracOp X).val =
        mixedAmp H K B₀ M ((productInj i).comp (Plane.F ℝ)) := by
      rw [hF, productAmpInj, mixedAmp_comp_right]
    have h2 (i : Fin 2) : (matrixAmp X K Osc.operator).val.comp (productAmpInj X i) =
        mixedAmp H K B₀ M (Osc.operator.comp (productInj i)) := by
      change (scalarAmpCLM' K B₀ M Osc.operator).val.comp (productAmpInj X i) = _
      rw [productAmpInj, mixedAmp_comp_left]
    have h3 (i : Fin 2) : mixedAmp H K B₀ M (D i) =
        (productAmpInj X i).comp (operatorValue X) -
          ε i • (matrixAmp X K Osc.operator).val.comp (productAmpInj X i) := by
      have hm : mixedAmp H K B₀ M (D i) =
          mixedAmp H K B₀ M ((productInj i).comp (Plane.F ℝ)) -
            ε i • mixedAmp H K B₀ M (Osc.operator.comp (productInj i)) := by
        change mixedAmpCLM H K B₀ M (D i) = mixedAmpCLM H K B₀ M _ - ε i • mixedAmpCLM H K B₀ M _
        rw [map_sub, map_smul]
      rw [hm, ← h1, ← h2, diracOp_val]
    refine ContinuousLinearMap.ext fun z => ?_
    rw [sub_apply, comp_apply, comp_apply, creation_apply, creation_apply, map_sum,
      sum_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hg : diracValue X (bottCoord X i ((amp X gradingMatrix).val e)) =
        ε i • diracValue X (bottCoord X i e) := by
      rw [bottCoord_grading, hs]
      change piCLM X (_ • _) = _ • piCLM X _
      exact map_smul _ _ _
    rw [add_apply, comp_apply, comp_apply, h3, hg, smul_apply, map_smul, map_smul]
    change productAmpInj X i (diracValue X (bottCoord X i e) (operatorValue X z)) -
        ε i • (matrixAmp X K Osc.operator).val
          (productAmpInj X i (diracValue X (bottCoord X i e) z)) =
      productAmpInj X i (diracValue X (bottCoord X i e) (operatorValue X z) -
          operatorValue X (diracValue X (bottCoord X i e) z)) +
        (productAmpInj X i (operatorValue X (diracValue X (bottCoord X i e) z)) -
          ε i • (matrixAmp X K Osc.operator).val
            (productAmpInj X i (diracValue X (bottCoord X i e) z)))
    rw [map_sub]
    abel
  rw [key]
  refine Submodule.sum_mem _ fun i _ => add_mem ?_ (mixedAmp_diracValue_compact X _ (hD i) _)
  refine mixedAmp_comp_compact X _ ?_
  have h := diracValue_commutator X (bottCoord X i e)
  have e' : diracValue X (bottCoord X i e) * operatorValue X -
      operatorValue X * diracValue X (bottCoord X i e) =
      -(operatorValue X * diracValue X (bottCoord X i e) -
        diracValue X (bottCoord X i e) * operatorValue X) := (neg_sub _ _).symm
  rw [e']
  exact neg_mem h

end Bost.KK.Bott11
