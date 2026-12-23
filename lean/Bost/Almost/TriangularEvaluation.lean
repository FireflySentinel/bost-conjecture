module

public import Bost.Almost.TriangularCycle

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {X X' Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup X'] [NormedSpace ℂ X'] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def transportedEvaluation (e : C(I,X) ≃L[ℂ] X') (f : X ≃L[ℂ] Y) (t : I) : X' →L[ℂ] Y :=
  f.toContinuousLinearMap.comp ((ContinuousMap.evalCLM ℂ t).comp e.symm.toContinuousLinearMap)

theorem transportedEvaluation_apply (e : C(I,X) ≃L[ℂ] X') (f : X ≃L[ℂ] Y) (t : I) (x : X') :
    transportedEvaluation e f t x = f (e.symm x t) := rfl

theorem transportedEvaluation_surjective (e : C(I,X) ≃L[ℂ] X') (f : X ≃L[ℂ] Y) (t : I) :
    Function.Surjective (transportedEvaluation e f t) := by
  intro y
  refine ⟨e (constSection (𝕜 := ℂ) (f.symm y)),?_⟩
  rw [transportedEvaluation_apply,e.symm_apply_apply]
  exact f.apply_symm_apply y

theorem transportedEvaluation_ker (e : C(I,X) ≃L[ℂ] X') (f : X ≃L[ℂ] Y) (t : I) (x : X')
    (h : transportedEvaluation e f t x = 0) : e.symm x t = 0 := by
  apply f.injective
  exact (transportedEvaluation_apply e f t x).symm.trans (h.trans (map_zero f).symm)

theorem transportedEvaluation_intertwine (e : C(I,X) ≃L[ℂ] X') (f : X ≃L[ℂ] Y) (t : I)
    (A : C(I,X) → C(I,X)) (B : X → X) (h : ∀ v, A v t = B (v t)) (x : X') :
    transportedEvaluation e f t (e (A (e.symm x))) = f (B (f.symm (transportedEvaluation e f t x))) := by
  rw [transportedEvaluation_apply,e.symm_apply_apply,h,transportedEvaluation_apply,f.symm_apply_apply]

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
    (E : BanachPair ℂ ℂ)
    (hL : ∀ a x, E.left a x = a • x) (hR : ∀ a x, E.right a x = a • x)
    (U : WeightedBanachPairAction L E (IsometricAction.trivial : IsometricAction ℂ G ℂ).toMonoidHom)
    (P Γ F : E.moduleOperatorAlgebra) (hP : P*P = P)
    (hA : ∀ g, (1-P)*actionPairHom E hL hR U g*P = 0)
    (hΓsq : Γ*Γ = 1) (hFsq : F*F = 1) (hodd : Γ*F = -(F*Γ))
    (hΓp : P*Γ = Γ*P) (hΓa : ∀ g, actionPairHom E hL hR U g*Γ = Γ*actionPairHom E hL hR U g)
    (hP' : ∀ g, U.translate g (E.operatorComponents P)-E.operatorComponents P ∈ E.compactOperators)
    (hF' : ∀ g, U.translate g (E.operatorComponents F)-E.operatorComponents F ∈ E.compactOperators)
    (hPc : Continuous fun g => U.translate g (E.operatorComponents P)-E.operatorComponents P)
    (hFc : Continuous fun g => U.translate g (E.operatorComponents F)-E.operatorComponents F)
    (t : I)

local notation "eL" => triangularRenormLeftEquiv E hL hR U P hP hA
local notation "eR" => triangularRenormRightEquiv E hL hR U P hP hA
local notation "fL" => triangularFiberLeftEquiv E hL hR U P hP hA t
local notation "fR" => triangularFiberRightEquiv E hL hR U P hP hA t
local notation "M" => triangularRenormPair E hL hR U P hP hA
local notation "N" => triangularFiberPair E hL hR U P hP hA t
local notation "vL" => transportedEvaluation eL fL t
local notation "vR" => transportedEvaluation eR fR t

local notation "Z" => triangularPathCycle E hL hR U P Γ F hP hA hΓsq hFsq hodd hΓp hΓa hP' hF' hPc hFc
local notation "C" => triangularFiberCycle E hL hR U P Γ F hP hA hΓsq hFsq hodd hΓp hΓa hP' hF' hPc hFc t

def triangularEvaluation : (Z).Evaluation t C where
  left := vL
  right := vR
  left_surjective := transportedEvaluation_surjective eL fL t
  right_surjective := transportedEvaluation_surjective eR fR t
  left_ker x hx := by
    have h := mem_closure_pathSpan_of_eval E.left (scalar_dense_left E hL) t ((eL).symm x) (transportedEvaluation_ker eL fL t x hx)
    have hh := renorm_leftSpan E.pathPair eL eR (triangularRenormLeft_lower E hL hR U P hP hA)
      (triangularRenormRight_lower E hL hR U P hP hA) {b | b t = 0} ((eL).symm x) h
    exact Eq.mp (congrArg (fun y : (M).Left => y ∈ (leftSpan M {b | b t = 0}).topologicalClosure) ((eL).apply_symm_apply x)) hh
  right_ker x hx := by
    have h := mem_closure_pathSpan_of_eval E.right (scalar_dense_right E hR) t ((eR).symm x) (transportedEvaluation_ker eR fR t x hx)
    have hh := renorm_rightSpan E.pathPair eL eR (triangularRenormLeft_lower E hL hR U P hP hA)
      (triangularRenormRight_lower E hL hR U P hP hA) {b | b t = 0} ((eR).symm x) h
    exact Eq.mp (congrArg (fun y : (M).Right => y ∈ (rightSpan M {b | b t = 0}).topologicalClosure) ((eR).apply_symm_apply x)) hh
  left_coeff b x := transportedEvaluation_intertwine eL fL t (E.pathPair.left b) (E.left (b t)) (fun _ => rfl) x
  right_coeff b x := transportedEvaluation_intertwine eR fR t (E.pathPair.right b) (E.right (b t)) (fun _ => rfl) x
  pairing x y := by
    change E.pairing ((fL).symm (vL x)) ((fR).symm (vR y)) = E.pathPair.pairing ((eL).symm x) ((eR).symm y) t
    rw [transportedEvaluation_apply,transportedEvaluation_apply,(fL).symm_apply_apply,(fR).symm_apply_apply]
    rfl
  left_group g x := transportedEvaluation_intertwine eL fL t
    (triangularPathHom U.leftAction (pairTriangularLeftProjection E P) (pairTriangularLeftProjection_sq E P hP)
      (pairTriangularLeftInvariant E hL hR U P hA) g)
    (triangularOp U.leftAction (pairTriangularLeftProjection E P) ((t : ℝ) : ℂ) g) (fun _ => rfl) x
  right_group g x := transportedEvaluation_intertwine eR fR t
    (triangularPathHom U.rightAction (pairTriangularRightProjection E P) (pairTriangularRightProjection_sq E P hP)
      (pairTriangularRightInvariant E hL hR U P hA) g)
    (triangularOp U.rightAction (pairTriangularRightProjection E P) ((t : ℝ) : ℂ) g) (fun _ => rfl) x
  left_source a x := map_smul (vL) a x
  right_source a x := map_smul (vR) a x
  left_grading x := transportedEvaluation_intertwine eL fL t (constOp E (E.operatorComponents Γ)).1
    (E.operatorComponents Γ).1 (fun _ => rfl) x
  right_grading x := transportedEvaluation_intertwine eR fR t (constOp E (E.operatorComponents Γ)).2
    (E.operatorComponents Γ).2 (fun _ => rfl) x
  left_op x := transportedEvaluation_intertwine eL fL t (constOp E (E.operatorComponents F)).1
    (E.operatorComponents F).1 (fun _ => rfl) x
  right_op x := transportedEvaluation_intertwine eR fR t (constOp E (E.operatorComponents F)).2
    (E.operatorComponents F).2 (fun _ => rfl) x

def triangularHomotopy : BanachHomotopy
    (triangularFiberCycle E hL hR U P Γ F hP hA hΓsq hFsq hodd hΓp hΓa hP' hF' hPc hFc 0)
    (triangularFiberCycle E hL hR U P Γ F hP hA hΓsq hFsq hodd hΓp hΓa hP' hF' hPc hFc 1) where
  path := Z
  start := triangularEvaluation E hL hR U P Γ F hP hA hΓsq hFsq hodd hΓp hΓa hP' hF' hPc hFc 0
  finish := triangularEvaluation E hL hR U P Γ F hP hA hΓsq hFsq hodd hΓp hΓa hP' hF' hPc hFc 1

end Bost.Lafforgue
