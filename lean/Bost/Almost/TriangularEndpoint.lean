module

public import Bost.Almost.TriangularDegenerate

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}

variable (x : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ)
    (IsometricAction.trivial : IsometricAction ℂ G ℂ) L)
    (hL : ∀ a y, x.E.left a y = a • y) (hR : ∀ a y, x.E.right a y = a • y)
    (hSL : ∀ (a : ℂ) y, x.cov.left a y = a • y) (hSR : ∀ (a : ℂ) y, x.cov.right.representation a y = a • y)
    (P Γ F : x.E.moduleOperatorAlgebra) (hP : P*P = P)
    (hA : ∀ g, (1-P)*actionPairHom x.E hL hR x.cov.group g*P = 0)
    (hΓsq : Γ*Γ = 1) (hFsq : F*F = 1) (hodd : Γ*F = -(F*Γ))
    (hΓp : P*Γ = Γ*P) (hΓa : ∀ g, actionPairHom x.E hL hR x.cov.group g*Γ = Γ*actionPairHom x.E hL hR x.cov.group g)
    (hP' : ∀ g, x.cov.group.translate g (x.E.operatorComponents P)-x.E.operatorComponents P ∈ x.E.compactOperators)
    (hF' : ∀ g, x.cov.group.translate g (x.E.operatorComponents F)-x.E.operatorComponents F ∈ x.E.compactOperators)
    (hPc : Continuous fun g => x.cov.group.translate g (x.E.operatorComponents P)-x.E.operatorComponents P)
    (hFc : Continuous fun g => x.cov.group.translate g (x.E.operatorComponents F)-x.E.operatorComponents F)
    (hΓ : x.E.operatorComponents Γ = x.grading) (hF : x.E.operatorComponents F = x.op)

local notation "U" => x.cov.group

local notation "eL" => triangularFiberLeftEquiv x.E hL hR U P hP hA 1
local notation "eR" => triangularFiberRightEquiv x.E hL hR U P hP hA 1

def triangularFiber_one_iso : x.Iso (triangularFiberCycle x.E hL hR U P Γ F hP hA hΓsq hFsq hodd hΓp hΓa hP' hF' hPc hFc 1) where
  left := eL
  right := eR
  left_coeff a y := (congrArg (fun v => eL (x.E.left a v)) ((eL).symm_apply_apply y)).symm
  right_coeff a y := (congrArg (fun v => eR (x.E.right a v)) ((eR).symm_apply_apply y)).symm
  pairing y z := by change x.E.pairing ((eL).symm (eL y)) ((eR).symm (eR z)) = x.E.pairing y z; rw [(eL).symm_apply_apply,(eR).symm_apply_apply]
  left_group g y := by
    change eL ((U).leftAction.action g y) = eL (triangularOp (U).leftAction (pairTriangularLeftProjection x.E P) (((1:I):ℝ):ℂ) g ((eL).symm (eL y)))
    rw [(eL).symm_apply_apply,triangularOp_apply]
    simp
  right_group g y := by
    change eR ((U).rightAction.action g y) = eR (triangularOp (U).rightAction (pairTriangularRightProjection x.E P) (((1:I):ℝ):ℂ) g ((eR).symm (eR y)))
    rw [(eR).symm_apply_apply,triangularOp_apply]
    simp
  left_source a y := by change eL (x.cov.left a y) = a • eL y; rw [hSL,map_smul]
  right_source a y := by change eR (x.cov.right.representation a y) = a • eR y; rw [hSR,map_smul]
  left_grading y := by change eL (x.grading.1 y) = eL ((x.E.operatorComponents Γ).1 ((eL).symm (eL y))); rw [hΓ,(eL).symm_apply_apply]
  right_grading y := by change eR (x.grading.2 y) = eR ((x.E.operatorComponents Γ).2 ((eR).symm (eR y))); rw [hΓ,(eR).symm_apply_apply]
  left_op y := by change eL (x.op.1 y) = eL ((x.E.operatorComponents F).1 ((eL).symm (eL y))); rw [hF,(eL).symm_apply_apply]
  right_op y := by change eR (x.op.2 y) = eR ((x.E.operatorComponents F).2 ((eR).symm (eR y))); rw [hF,(eR).symm_apply_apply]

end Bost.Lafforgue
