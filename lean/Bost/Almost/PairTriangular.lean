module

public import Bost.Almost.TriangularAction
public import Bost.Almost.PairRenorm
public import Bost.Almost.ScalarCovariance
public import Bost.Lafforgue.Homotopy.Perturb
public import Bost.LocallyCompact.BanachPairOperatorAlgebra

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
    (E : BanachPair ℂ ℂ)
    (hL : ∀ a x, E.left a x = a • x) (hR : ∀ a x, E.right a x = a • x)
    (U : WeightedBanachPairAction L E (IsometricAction.trivial : IsometricAction ℂ G ℂ).toMonoidHom)

include hL hR in
theorem actionPair_module (g : G) : E.IsModuleOperator ((U.leftAction.action g⁻¹).toContinuousLinearMap,(U.rightAction.action g).toContinuousLinearMap) := by
  constructor
  · intro a y
    rw [hL,hL]
    exact map_smul _ _ _
  · intro a x
    rw [hR,hR]
    exact map_smul _ _ _
  · intro y x
    change E.pairing (U.leftAction.action g⁻¹ y) x = E.pairing y (U.rightAction.action g x)
    have h := U.pairing_compatible g (U.leftAction.action g⁻¹ y) x
    change E.pairing (U.leftAction.action g (U.leftAction.action g⁻¹ y)) (U.rightAction.action g x) =
      E.pairing (U.leftAction.action g⁻¹ y) x at h
    rw [act_act_inv] at h
    exact h.symm

def actionPairHom : G →* E.moduleOperatorAlgebra where
  toFun g := E.moduleOperator ((U.leftAction.action g⁻¹).toContinuousLinearMap,(U.rightAction.action g).toContinuousLinearMap)
    (actionPair_module E hL hR U g)
  map_one' := by
    apply Subtype.ext
    apply E.operatorComponents_injective
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
    · change U.leftAction.action (1:G)⁻¹ x = x
      rw [inv_one,map_one]; rfl
    · change U.rightAction.action 1 x = x
      rw [map_one]; rfl
  map_mul' g k := by
    apply Subtype.ext
    apply E.operatorComponents_injective
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
    · change U.leftAction.action (g*k)⁻¹ x = U.leftAction.action k⁻¹ (U.leftAction.action g⁻¹ x)
      rw [mul_inv_rev,map_mul]; rfl
    · change U.rightAction.action (g*k) x = U.rightAction.action g (U.rightAction.action k x)
      rw [map_mul]; rfl

variable (P : E.moduleOperatorAlgebra) (hP : P*P = P)
  (hA : ∀ g, (1-P)*actionPairHom E hL hR U g*P = 0)

abbrev pairTriangularRightProjection : E.Right →L[ℂ] E.Right := (E.operatorComponents P).2
abbrev pairTriangularLeftProjection : E.Left →L[ℂ] E.Left := 1-(E.operatorComponents P).1

include hP in
theorem pairTriangularRightProjection_sq : pairTriangularRightProjection E P * pairTriangularRightProjection E P = pairTriangularRightProjection E P :=
  congrArg (fun T : E.moduleOperatorAlgebra => (E.operatorComponents T).2) hP

include hP in
theorem pairTriangularLeftProjection_sq : pairTriangularLeftProjection E P * pairTriangularLeftProjection E P = pairTriangularLeftProjection E P := by
  have h := congrArg (fun T : E.moduleOperatorAlgebra => (E.operatorComponents T).1) hP
  change (E.operatorComponents P).1*(E.operatorComponents P).1 = (E.operatorComponents P).1 at h
  let p := (E.operatorComponents P).1
  change (1-p)*(1-p) = 1-p
  have hp : p*p = p := h
  rw [mul_sub,sub_mul,one_mul,mul_one,sub_mul,one_mul,hp,sub_self,sub_zero]

include hA in
theorem pairTriangularRightInvariant (g : G) :
    (1-pairTriangularRightProjection E P)*(U.rightAction.action g).toContinuousLinearMap*pairTriangularRightProjection E P = 0 :=
  congrArg (fun T : E.moduleOperatorAlgebra => (E.operatorComponents T).2) (hA g)

include hA in
theorem pairTriangularLeftInvariant (g : G) :
    (1-pairTriangularLeftProjection E P)*(U.leftAction.action g).toContinuousLinearMap*pairTriangularLeftProjection E P = 0 := by
  have h := congrArg (fun T : E.moduleOperatorAlgebra => (E.operatorComponents T).1) (hA g⁻¹)
  change (E.operatorComponents P).1*((U.leftAction.action g⁻¹⁻¹).toContinuousLinearMap*(1-(E.operatorComponents P).1)) = 0 at h
  rw [inv_inv,← mul_assoc] at h
  change (1-(1-(E.operatorComponents P).1))*(U.leftAction.action g).toContinuousLinearMap*(1-(E.operatorComponents P).1) = 0
  rwa [sub_sub_cancel]

include hA hP in
theorem pairTriangularMul (t : ℂ) (g k : G) :
    contractionDeform P t (actionPairHom E hL hR U (g*k)) =
      contractionDeform P t (actionPairHom E hL hR U g)*contractionDeform P t (actionPairHom E hL hR U k) := by
  rw [map_mul]
  exact contractionDeform_mul hP (hA g) (hA k) t

include hA hP in
theorem pairTriangular_inverse (t : ℂ) (g : G) :
    contractionDeform P t (actionPairHom E hL hR U g)*contractionDeform P t (actionPairHom E hL hR U g⁻¹) = 1 := by
  rw [← pairTriangularMul E hL hR U P hP hA,mul_inv_cancel,map_one,contractionDeform_id hP]

theorem pairTriangular_right_component (t : ℂ) (g : G) :
    (E.operatorComponents (contractionDeform P t (actionPairHom E hL hR U g))).2 =
      triangularOp U.rightAction (pairTriangularRightProjection E P) t g := rfl

theorem pairTriangular_left_component (t : ℂ) (g : G) :
    (E.operatorComponents (contractionDeform P t (actionPairHom E hL hR U g⁻¹))).1 =
      triangularOp U.leftAction (pairTriangularLeftProjection E P) t g := by
  change (U.leftAction.action g⁻¹⁻¹).toContinuousLinearMap +
    (t-1) • ((1-(E.operatorComponents P).1)*((U.leftAction.action g⁻¹⁻¹).toContinuousLinearMap*(E.operatorComponents P).1)) =
    (U.leftAction.action g).toContinuousLinearMap + (t-1) •
    ((1-(E.operatorComponents P).1)*(U.leftAction.action g).toContinuousLinearMap*(1-(1-(E.operatorComponents P).1)))
  rw [inv_inv,sub_sub_cancel,mul_assoc]

include hA hP in
theorem pairTriangular_invariant (t : ℂ) (g : G) (y : E.Left) (x : E.Right) :
    E.pairing (triangularOp U.leftAction (pairTriangularLeftProjection E P) t g y)
      (triangularOp U.rightAction (pairTriangularRightProjection E P) t g x) = E.pairing y x := by
  let T := contractionDeform P t (actionPairHom E hL hR U g⁻¹)
  let S := contractionDeform P t (actionPairHom E hL hR U g)
  have h := T.property.pairing y ((E.operatorComponents S).2 x)
  change E.pairing ((E.operatorComponents T).1 y) ((E.operatorComponents S).2 x) =
    E.pairing y ((E.operatorComponents (T*S)).2 x) at h
  have hmul : T*S = 1 := by
    change contractionDeform P t (actionPairHom E hL hR U g⁻¹)*contractionDeform P t (actionPairHom E hL hR U g) = 1
    rw [← pairTriangularMul E hL hR U P hP hA,inv_mul_cancel,map_one,contractionDeform_id hP]
  have hh : E.pairing ((E.operatorComponents T).1 y) ((E.operatorComponents S).2 x) = E.pairing y x := by
    exact h.trans (congrArg (fun R : E.moduleOperatorAlgebra => E.pairing y ((E.operatorComponents R).2 x)) hmul)
  exact (congrArg₂ (fun l r => E.pairing (l y) (r x))
    (pairTriangular_left_component E hL hR U P t g) (pairTriangular_right_component E hL hR U P t g)).symm.trans hh

end Bost.Lafforgue
