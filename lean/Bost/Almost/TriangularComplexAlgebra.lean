module

public import Bost.Almost.TriangularEvaluation

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
  (x : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) L)
  (hL : ∀ a y, x.E.left a y = a • y) (hR : ∀ a y, x.E.right a y = a • y)
  (hSL : ∀ (a : ℂ) y, x.cov.left a y = a • y) (hSR : ∀ (a : ℂ) y, x.cov.right.representation a y = a • y)
  (d J : x.E.moduleOperatorAlgebra)
  (hd : d*d = 0) (hJ : d*J+J*d = 1)
  (hdinv : ∀ g, x.cov.group.translate g (x.E.operatorComponents d) = x.E.operatorComponents d)
  (hJc : ∀ g, x.cov.group.translate g (x.E.operatorComponents J)-x.E.operatorComponents J ∈ x.E.compactOperators)
  (hJcont : Continuous fun g => x.cov.group.translate g (x.E.operatorComponents J)-x.E.operatorComponents J)
  (hF : x.E.operatorComponents (d+J*d*J) = x.op)
  (hFsq : composeOperator x.op x.op = operatorId x.E)

local notation "U" => x.cov.group
local notation "A" => actionPairHom x.E hL hR x.cov.group
local notation "P" => d*J
local notation "Γ" => x.E.moduleOperator x.grading x.grading_module
local notation "F" => d+J*d*J

variable (hΓd : x.E.moduleOperator x.grading x.grading_module*d = -(d*x.E.moduleOperator x.grading x.grading_module))
  (hΓJ : x.E.moduleOperator x.grading x.grading_module*J = -(J*x.E.moduleOperator x.grading x.grading_module))

theorem moduleOperator_injective : Function.Injective (fun T : x.E.moduleOperatorAlgebra => x.E.operatorComponents T) :=
  fun _ _ h => Subtype.ext (x.E.operatorComponents_injective h)

include hdinv in
theorem differential_commute_action (g : G) : A g*d = d*A g := by
  have h : A g*d*A g⁻¹ = d := by
    apply moduleOperator_injective x
    exact (actionPair_conjugate x.E hL hR U g d).trans (hdinv g)
  calc A g*d = (A g*d*A g⁻¹)*A g := by rw [mul_assoc (A g*d),← map_mul,inv_mul_cancel,map_one,mul_one]
    _ = d*A g := by rw [h]

theorem grading_commute_action (g : G) : A g*Γ = Γ*A g := by
  have h : A g*Γ*A g⁻¹ = Γ := by
    apply moduleOperator_injective x
    exact (actionPair_conjugate x.E hL hR U g Γ).trans (x.grading_translate g)
  calc A g*Γ = (A g*Γ*A g⁻¹)*A g := by rw [mul_assoc (A g*Γ),← map_mul,inv_mul_cancel,map_one,mul_one]
    _ = Γ*A g := by rw [h]

include hΓd hΓJ in
theorem grading_commute_projection : P*Γ = Γ*P := by
  have hj : J*Γ = -(Γ*J) := (neg_neg _).symm.trans (congrArg Neg.neg hΓJ).symm
  calc d*J*Γ = d*(J*Γ) := mul_assoc _ _ _
    _ = d*(-(Γ*J)) := congrArg (d*·) hj
    _ = -(d*(Γ*J)) := mul_neg d _
    _ = -((d*Γ)*J) := congrArg Neg.neg (mul_assoc d Γ J).symm
    _ = (-(d*Γ))*J := (neg_mul (d*Γ) J).symm
    _ = (Γ*d)*J := congrArg (· * J) hΓd.symm
    _ = Γ*(d*J) := mul_assoc _ _ _

include hd hJ hdinv in
theorem complex_triangular (g : G) : (1-P)*A g*P = 0 :=
  contraction_triangular hd hJ (differential_commute_action x hL hR d hdinv g)

include hdinv hJc in
theorem projection_defect_compact (g : G) : (U).translate g (x.E.operatorComponents P)-x.E.operatorComponents P ∈ x.E.compactOperators := by
  change (U).translate g (composeOperator (x.E.operatorComponents d) (x.E.operatorComponents J)) -
    composeOperator (x.E.operatorComponents d) (x.E.operatorComponents J) ∈ x.E.compactOperators
  rw [x.cov.translate_compose,hdinv,← compose_sub_right]
  exact compose_compact_left d.property (hJc g)

include hdinv hJcont in
theorem projection_defect_continuous : Continuous fun g => (U).translate g (x.E.operatorComponents P)-x.E.operatorComponents P := by
  have h := continuous_compose (continuous_const (y := x.E.operatorComponents d)) hJcont
  refine h.congr fun g => ?_
  change composeOperator (x.E.operatorComponents d) ((U).translate g (x.E.operatorComponents J)-x.E.operatorComponents J) =
    (U).translate g (composeOperator (x.E.operatorComponents d) (x.E.operatorComponents J)) - composeOperator (x.E.operatorComponents d) (x.E.operatorComponents J)
  rw [x.cov.translate_compose,hdinv,compose_sub_right]

include hF hSL hSR in
theorem normalized_defect_compact (g : G) : (U).translate g (x.E.operatorComponents F)-x.E.operatorComponents F ∈ x.E.compactOperators := by
  have h := x.defects.localizedConjugate g 1
  have hsrc : x.cov.sourceOperator 1 = operatorId x.E := by
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z
    · change x.cov.left 1 z = z; rw [hSL,one_smul]
    · change x.cov.right.representation 1 z = z; rw [hSR,one_smul]
  rw [hsrc,compose_id_right] at h
  rwa [hF]

include hF hSL hSR in
theorem normalized_defect_continuous : Continuous fun g => (U).translate g (x.E.operatorComponents F)-x.E.operatorComponents F := by
  have h := x.defects.continuous_localizedConjugate 1
  have hsrc : x.cov.sourceOperator 1 = operatorId x.E := by
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z
    · change x.cov.left 1 z = z; rw [hSL,one_smul]
    · change x.cov.right.representation 1 z = z; rw [hSR,one_smul]
  rw [hsrc] at h
  rw [hF]
  exact h.congr fun g => compose_id_right _

local notation "hP" => And.left (contraction_projections hd hJ)
local notation "hA" => complex_triangular x hL hR d J hd hJ hdinv

include hF hFsq in
theorem normalized_square : F*F = 1 := by
  apply Subtype.ext
  apply x.E.operatorComponents_injective
  change composeOperator (x.E.operatorComponents F) (x.E.operatorComponents F) = operatorId x.E
  rw [hF,hFsq]

include hF in
theorem normalized_odd : Γ*F = -(F*Γ) := by
  apply Subtype.ext
  apply x.E.operatorComponents_injective
  change composeOperator x.grading (x.E.operatorComponents F) = -composeOperator (x.E.operatorComponents F) x.grading
  rw [hF,x.op_odd]

theorem grading_square : Γ*Γ = 1 := by
  apply Subtype.ext
  apply x.E.operatorComponents_injective
  exact x.grading_sq


end Bost.Lafforgue
