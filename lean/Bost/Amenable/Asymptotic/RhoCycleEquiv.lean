module

public import Bost.Amenable.Asymptotic.RhoSymbolFull
public import Bost.Amenable.Asymptotic.SymbolExpand

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap Complex
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11 Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance rhoCycleEquiv1 : Fact (IsCStar ℂ (plane2.{u} G).susp.alg.carrier) :=
  ⟨(plane2.{u} G).susp.admissible.2.1⟩

local instance rhoCycleEquiv2 :
    CStarAlgebra (innerModule.{u} G).module.hilbert.adjointable :=
  HilbertModule.complexAdjointable (innerModule.{u} G).module.hilbert

theorem pairGrade_matrix :
    pairGrade (innerModule.{u} G).module.hilbert = matrixOp (innerModule.{u} G) 1 0 0 (-1) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun z => ?_)
  rw [matrixOp_apply]
  apply SumSpace.ext
  · change z.1 = z.1 + 0
    rw [add_zero]
  · change -z.2 = 0 + -z.2
    rw [zero_add]

theorem middleFamily_neg_one (y : openCube 1) : middleFamily.{u} G (-1) y = -1 := by
  have h : middleFamily.{u} G (-1) = -1 := by
    have h1 := middleFamily_add.{u} G (-1) 1
    have e : middleFamily.{u} G (-1 + 1) = 0 := by
      have h0 := middleFamily_add.{u} G 0 0
      have e0 : middleFamily.{u} G (0 + 0) = middleFamily G 0 :=
        congrArg (middleFamily G) (add_zero 0)
      have z : middleFamily.{u} G 0 = 0 := left_eq_add.mp (e0.symm.trans h0)
      exact (congrArg (middleFamily G) (neg_add_cancel 1)).trans z
    rw [middleFamily_one] at h1
    exact eq_neg_of_add_eq_zero_left (h1.symm.trans e)
  rw [h]
  rfl

theorem symbolGradeOp_value (y : openCube 1) :
    matrixOp (innerModule.{u} G) (middleFamily G 1 y) (middleFamily G 0 y)
        (middleFamily G 0 y) (middleFamily G (-1) y) =
      pairGrade (innerModule.{u} G).module.hilbert := by
  have h1 : middleFamily.{u} G 1 y = 1 := by
    rw [middleFamily_one]
    rfl
  rw [pairGrade_matrix, h1, middleFamily_zero_apply, middleFamily_neg_one]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem cls_rho_eq_symbol
    (hρ : SymbolVanishes (star rhoAlpha * rhoAlpha + star rhoBeta * rhoBeta - 1)) :
    cls (symbolCycle.{u} G rhoAlpha rhoBeta hρ) =
      cls (rhoOddCycle (B := plane2.{u} G) (idCycle G)).suspensionCycle := by
  have hop : symbolFullOp.{u} G rhoAlpha rhoBeta =
      (show (outerModule.{u} G).module.hilbert.adjointable from
        (rhoOddCycle (B := plane2.{u} G) (idCycle G)).suspensionCycle.operator) := by
    rw [symbolFullOp_expand]
    refine Subtype.ext (ContinuousLinearMap.ext fun z => ZeroAtInftyContinuousMap.ext fun y => ?_)
    have h := symbolFullOp_value.{u} G y
    have hs : rhoSymmetry.{u} G =
        (rhoOddCycle (B := plane2.{u} G) (idCycle G)).toSymmetric.operator := rhoSymmetry_eq G
    rw [hs] at h
    exact congrArg (fun T => T.val ((show C₀(openCube 1, (sumModule
      (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert).V) from z) y)) h
  have hgrade : symbolGradeOp.{u} G =
      (show (outerModule.{u} G).module.hilbert.adjointable from
        (rhoOddCycle (B := plane2.{u} G) (idCycle G)).suspensionCycle.grading) := by
    rw [symbolGradeOp_expand]
    refine Subtype.ext (ContinuousLinearMap.ext fun z => ZeroAtInftyContinuousMap.ext fun y => ?_)
    exact congrArg (fun T => T.val ((show C₀(openCube 1, (sumModule
      (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert).V) from z) y))
      (symbolGradeOp_value.{u} G y)
  have u : CycleEquiv (symbolCycle.{u} G rhoAlpha rhoBeta hρ).toKasparovCycle
      (rhoOddCycle (B := plane2.{u} G) (idCycle G)).suspensionCycle.toKasparovCycle :=
    { map := ContinuousLinearEquiv.refl ℂ _
      right := fun _ _ => rfl
      inner := fun _ _ => rfl
      action := fun _ _ => rfl
      grading := fun x => congrArg (fun T : (outerModule.{u} G).module.hilbert.adjointable =>
        T.val x) hgrade
      representation := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      operator := fun x => congrArg (fun T : (outerModule.{u} G).module.hilbert.adjointable =>
        T.val x) hop }
  exact CycleEquiv.mk_eq u

end Bost.Asymptotic
