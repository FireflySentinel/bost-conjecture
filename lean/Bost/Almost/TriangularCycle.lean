module

public import Bost.Almost.TriangularPathCycle
public import Bost.Lafforgue.Homotopy.Degenerate

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}

section Scalar

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]
  (β : IsometricAction ℂ G B) (M : BanachPair ℂ B)
  (V : WeightedBanachPairAction L M β.toMonoidHom)
  (hld : Dense (leftSpan M Set.univ : Set (M).Left)) (hrd : Dense (rightSpan M Set.univ : Set (M).Right))
  (Γ F : M.Operator) (hΓ : M.IsModuleOperator Γ) (hF : M.IsModuleOperator F)
  (hΓsq : composeOperator Γ Γ = operatorId M) (hFsq : composeOperator F F = operatorId M)
  (hodd : composeOperator Γ F = -composeOperator F Γ)
  (hΓinv : ∀ g, V.translate g Γ = Γ)
  (hdef : (scalarSourceCovariance β M V).HasCompactDefects F)

def scalarInvolutiveCycle : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β L where
  E := M
  cov := scalarSourceCovariance β M V
  dense_left := hld
  dense_right := hrd
  grading := Γ
  grading_module := hΓ
  grading_sq := hΓsq
  grading_source a := by rw [scalarSourceCov_source,compose_smul_left,compose_smul_right,compose_id_left,compose_id_right]
  grading_translate := hΓinv
  op := F
  op_module := hF
  op_odd := hodd
  defects := hdef
  square a := by rw [hFsq,sub_self,compose_zero_left]; exact M.compactOperators.zero_mem

theorem scalarInvolutive_degenerate (hFinv : ∀ g, V.translate g F = F) :
    (scalarInvolutiveCycle β M V hld hrd Γ F hΓ hF hΓsq hFsq hodd hΓinv hdef).Degenerate where
  commute a := by change composeOperator F (a • operatorId M) = composeOperator (a • operatorId M) F; rw [compose_smul_left,compose_smul_right,compose_id_left,compose_id_right]
  square a := by change composeOperator (composeOperator F F-operatorId M) _ = 0; rw [hFsq,sub_self,compose_zero_left]
  invariant g a := by change composeOperator (V.translate g F-F) _ = 0; rw [hFinv,sub_self,compose_zero_left]

end Scalar

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]

theorem transported_square (E : BanachPair ℂ ℂ) (M : BanachPair ℂ B) (φ : E.Operator →L[ℂ] M.Operator)
    (hφ : ∀ T S, φ (composeOperator (E := E) T S) = composeOperator (E := M) (φ T) (φ S))
    (hi : φ (operatorId E) = operatorId M) (T : E.moduleOperatorAlgebra) (hT : T*T = 1) :
    composeOperator (E := M) (φ (E.operatorComponents T)) (φ (E.operatorComponents T)) = operatorId M :=
  (hφ _ _).symm.trans ((congrArg (fun S : E.moduleOperatorAlgebra => φ (E.operatorComponents S)) hT).trans hi)

theorem transported_odd (E : BanachPair ℂ ℂ) (M : BanachPair ℂ B) (φ : E.Operator →L[ℂ] M.Operator)
    (hφ : ∀ T S, φ (composeOperator (E := E) T S) = composeOperator (E := M) (φ T) (φ S))
    (Γ F : E.moduleOperatorAlgebra) (h : Γ*F = -(F*Γ)) :
    composeOperator (E := M) (φ (E.operatorComponents Γ)) (φ (E.operatorComponents F)) =
      -composeOperator (E := M) (φ (E.operatorComponents F)) (φ (E.operatorComponents Γ)) := by
  rw [← hφ,← hφ,← map_neg]
  exact congrArg (fun S : E.moduleOperatorAlgebra => φ (E.operatorComponents S)) h

variable (E : BanachPair ℂ ℂ)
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

include hP hA in
theorem triangularConjugate_of_commute (S : E.moduleOperatorAlgebra) (g : G) (t : ℂ)
    (hs : deformedPair E hL hR U P g t*S = S*deformedPair E hL hR U P g t) :
    triangularConjugate E hL hR U P S g t = E.operatorComponents S := by
  have h : deformedPair E hL hR U P g t*S*deformedPair E hL hR U P g⁻¹ t = S := by
    rw [hs,mul_assoc,pairTriangular_inverse E hL hR U P hP hA,mul_one]
  exact congrArg (fun T : E.moduleOperatorAlgebra => E.operatorComponents T) h

include hΓp hΓa hP hA in
theorem triangularConjugate_grading (g : G) (t : ℂ) :
    triangularConjugate E hL hR U P Γ g t = E.operatorComponents Γ :=
  triangularConjugate_of_commute E hL hR U P hP hA Γ g t
    (contractionDeform_commute_with P (actionPairHom E hL hR U g) Γ t hΓp (hΓa g))

local notation "Ψ" => triangularFiberOp E hL hR U P hP hA
local notation "𝓜" => triangularFiberPair E hL hR U P hP hA
local notation "𝓤" => triangularFiberCovariance E hL hR U P hP hA

include hΓp hΓa hP hA in
theorem triangularFiber_grading (t : I) (g : G) : (𝓤 t).group.translate g ((Ψ t) (E.operatorComponents Γ)) = (Ψ t) (E.operatorComponents Γ) := by
  rw [triangularFiberOp_translate,triangularConjugate_grading E hL hR U P Γ hP hA hΓp hΓa]

def triangularFiberCycle (t : I) : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ)
    (IsometricAction.trivial : IsometricAction ℂ G ℂ) L where
  E := 𝓜 t
  cov := 𝓤 t
  dense_left := scalar_dense_left _ (triangularFiber_left_scalar E hL hR U P hP hA t)
  dense_right := scalar_dense_right _ (triangularFiber_right_scalar E hL hR U P hP hA t)
  grading := (Ψ t) (E.operatorComponents Γ)
  grading_module := triangularFiberOp_module E hL hR U P hP hA t _ Γ.property
  grading_sq := transported_square E (𝓜 t) (Ψ t) (triangularFiberOp_compose E hL hR U P hP hA t)
    (triangularFiberOp_id E hL hR U P hP hA t) Γ hΓsq
  grading_source a := by
    change composeOperator _ (a • operatorId (𝓜 t)) = composeOperator (a • operatorId (𝓜 t)) _
    rw [compose_smul_left,compose_smul_right,compose_id_left,compose_id_right]
  grading_translate := triangularFiber_grading E hL hR U P Γ hP hA hΓp hΓa t
  op := (Ψ t) (E.operatorComponents F)
  op_module := triangularFiberOp_module E hL hR U P hP hA t _ F.property
  op_odd := transported_odd E (𝓜 t) (Ψ t) (triangularFiberOp_compose E hL hR U P hP hA t) Γ F hodd
  defects := triangularFiber_defects E hL hR U P hP hA t F hP' hF' hPc hFc
  square a := by
    have hm := transported_square E (𝓜 t) (Ψ t) (triangularFiberOp_compose E hL hR U P hP hA t)
      (triangularFiberOp_id E hL hR U P hP hA t) F hFsq
    rw [hm,sub_self,compose_zero_left]
    exact (𝓜 t).compactOperators.zero_mem

local notation "eL" => triangularRenormLeftEquiv E hL hR U P hP hA
local notation "eR" => triangularRenormRightEquiv E hL hR U P hP hA
local notation "M" => triangularRenormPair E hL hR U P hP hA
local notation "V" => triangularRenormGroup E hL hR U P hP hA
local notation "β" => sectionAction (J := I) (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local notation "Φ" => triangularConstOp E hL hR U P hP hA

include hL in
theorem triangularPath_dense_left : Dense (leftSpan M Set.univ : Set (M).Left) := by
  intro x
  apply subset_closure
  refine Submodule.subset_span ⟨1,Set.mem_univ _,x,?_⟩
  change (eL) (E.pathPair.left 1 ((eL).symm x)) = x
  have h : E.pathPair.left 1 ((eL).symm x) = (eL).symm x := ContinuousMap.ext fun t => by
    change E.left 1 ((eL).symm x t) = (eL).symm x t
    rw [hL,one_smul]
  rw [h,(eL).apply_symm_apply]

include hR in
theorem triangularPath_dense_right : Dense (rightSpan M Set.univ : Set (M).Right) := by
  intro x
  apply subset_closure
  refine Submodule.subset_span ⟨1,Set.mem_univ _,x,?_⟩
  change (eR) (E.pathPair.right 1 ((eR).symm x)) = x
  have h : E.pathPair.right 1 ((eR).symm x) = (eR).symm x := ContinuousMap.ext fun t => by
    change E.right 1 ((eR).symm x t) = (eR).symm x t
    rw [hR,one_smul]
  rw [h,(eR).apply_symm_apply]

include hΓp hΓa hP hA hPc in
theorem triangularPath_grading (g : G) : (V).translate g (Φ (E.operatorComponents Γ)) = Φ (E.operatorComponents Γ) := by
  have hc : Continuous fun g => U.translate g (E.operatorComponents Γ)-E.operatorComponents Γ := by
    refine (continuous_const (y := (0:E.Operator))).congr (fun g => ?_)
    have h' : actionPairHom E hL hR U g*Γ*actionPairHom E hL hR U g⁻¹ = Γ := by
      rw [hΓa g,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
    have hh := (actionPair_conjugate E hL hR U g Γ).symm.trans (congrArg (fun S : E.moduleOperatorAlgebra => E.operatorComponents S) h')
    rw [hh,sub_self]
  rw [triangularConstOp_translate E hL hR U P hP hA Γ hPc hc]
  have he : triangularConjugatePath E hL hR U P Γ hPc hc g = constSection (𝕜 := ℂ) (E.operatorComponents Γ) :=
    ContinuousMap.ext fun t => triangularConjugate_grading E hL hR U P Γ hP hA hΓp hΓa g ((t : ℝ) : ℂ)
  rw [he]
  rfl

def triangularPathCycle : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β L :=
  scalarInvolutiveCycle β M V (triangularPath_dense_left E hL hR U P hP hA) (triangularPath_dense_right E hL hR U P hP hA)
    (Φ (E.operatorComponents Γ)) (Φ (E.operatorComponents F))
    (triangularConstOp_module E hL hR U P hP hA _ Γ.property) (triangularConstOp_module E hL hR U P hP hA _ F.property)
    (transported_square E M Φ (triangularConstOp_compose E hL hR U P hP hA) (triangularConstOp_id E hL hR U P hP hA) Γ hΓsq)
    (transported_square E M Φ (triangularConstOp_compose E hL hR U P hP hA) (triangularConstOp_id E hL hR U P hP hA) F hFsq)
    (transported_odd E M Φ (triangularConstOp_compose E hL hR U P hP hA) Γ F hodd)
    (triangularPath_grading E hL hR U P Γ hP hA hΓp hΓa hPc)
    (triangularPath_defects E hL hR U P hP hA F hPc hFc hP' hF')

end Bost.Lafforgue
