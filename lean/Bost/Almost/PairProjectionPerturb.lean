module

public import Bost.Lafforgue.Homotopy.Perturb
public import Bost.Almost.ScalarCovariance

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {L : ContinuousLength G}
  (x : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) L)
  (hSL : ∀ (a : ℂ) y, x.cov.left a y = a • y) (hSR : ∀ (a : ℂ) y, x.cov.right.representation a y = a • y)
  (P : x.E.Operator) (hm : x.E.IsModuleOperator P)
  (hΓ : composeOperator (E := x.E) x.grading P = composeOperator (E := x.E) P x.grading)
  (hG : ∀ g, x.cov.group.translate g P = P) (hK : operatorId x.E-P ∈ x.E.compactOperators)

local notation "Γ" => x.grading
local notation "F" => x.op
local notation "K" => operatorId x.E-P
local notation "U" => x.cov.group

omit [IsTopologicalGroup G] in
include hSL hSR in
theorem projectionPerturb_source (a : ℂ) : x.cov.sourceOperator a = a • operatorId x.E := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro y
  · exact hSL a y
  · exact hSR a y

omit [IsTopologicalGroup G] in
theorem projectionPerturb_translate_id (g : G) : (U).translate g (operatorId x.E) = operatorId x.E := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro y
  · exact act_act_inv (U).leftAction g y
  · exact act_act_inv (U).rightAction g y

include hSL hSR in
omit [IsTopologicalGroup G] in
theorem projectionPerturb_invariant_defects (T : x.E.Operator) (h : ∀ g, (U).translate g T = T) : x.cov.HasCompactDefects T where
  commutator a := by rw [projectionPerturb_source x hSL hSR,compose_smul_left,compose_smul_right,compose_id_left,compose_id_right,sub_self]; exact x.E.compactOperators.zero_mem
  localizedConjugate g a := by rw [h,sub_self,compose_zero_left]; exact x.E.compactOperators.zero_mem
  continuous_localizedConjugate a := continuous_const.congr fun g => by rw [h,sub_self,compose_zero_left]

omit [IsTopologicalGroup G] in
include hSL hSR hG hK in
theorem projectionPerturb_Knegligible : Negligible x.cov K where
  defects := projectionPerturb_invariant_defects x hSL hSR _ (fun g => by rw [map_sub,projectionPerturb_translate_id,hG])
  left a := by rw [projectionPerturb_source x hSL hSR,compose_smul_right,compose_id_right]; exact x.E.compactOperators.smul_mem _ hK
  right a := by rw [projectionPerturb_source x hSL hSR,compose_smul_left,compose_id_left]; exact x.E.compactOperators.smul_mem _ hK

def projectionPerturb_operator : x.E.Operator := composeOperator (E := x.E) P (composeOperator (E := x.E) F P)

omit [IsTopologicalGroup G] in
include hm in
theorem projectionPerturb_module : x.E.IsModuleOperator (projectionPerturb_operator x P) :=
  compose_isModuleOperator hm (compose_isModuleOperator x.op_module hm)

omit [IsTopologicalGroup G] in
include hΓ in
theorem projectionPerturb_odd : composeOperator (E := x.E) Γ (projectionPerturb_operator x P) = -composeOperator (E := x.E) (projectionPerturb_operator x P) Γ := by
  change composeOperator (E := x.E) Γ (composeOperator (E := x.E) P (composeOperator (E := x.E) F P)) = _
  rw [← compose_assoc (E := x.E),hΓ,compose_assoc (E := x.E),← compose_assoc (E := x.E) Γ F P,x.op_odd,compose_neg_left (E := x.E),compose_neg_right (E := x.E),compose_assoc (E := x.E) F Γ P,hΓ,← compose_assoc (E := x.E) F P Γ,← compose_assoc (E := x.E) P (composeOperator (E := x.E) F P) Γ]
  rfl

include hSL hSR hm hG hK in
theorem projectionPerturb_difference : Negligible x.cov (projectionPerturb_operator x P-F) := by
  have hk := projectionPerturb_Knegligible x hSL hSR P hG hK
  have hkm := isModuleOperator_sub (isModuleOperator_id x.E) hm
  have hPdef := projectionPerturb_invariant_defects x hSL hSR P hG
  have h1 := negligible_compose_left x.cov hkm x.op_module hk x.defects
  have h2 := negligible_compose_left x.cov (compose_isModuleOperator hkm x.op_module) hm h1 hPdef
  have h3 := negligible_compose_right x.cov hkm x.op_module hk x.defects
  have he : projectionPerturb_operator x P-F = -(composeOperator (E := x.E) (composeOperator (E := x.E) K F) P + composeOperator (E := x.E) F K) := by
    apply Prod.ext
    · change P.1*(F.1*P.1)-F.1 = -(P.1*(F.1*(1-P.1))+((1-P.1)*F.1)); noncomm_ring
    · change P.2*(F.2*P.2)-F.2 = -(((1-P.2)*F.2)*P.2+F.2*(1-P.2)); noncomm_ring
  rw [he]
  exact negligible_neg x.cov (negligible_add x.cov h2 h3)

def projectionPerturb_path : x.OpPath := x.perturbPath (projectionPerturb_operator x P-F)
  (projectionPerturb_difference x hSL hSR P hm hG hK)
  (isModuleOperator_sub (projectionPerturb_module x P hm) x.op_module)
  (by rw [compose_sub_left (E := x.E),compose_sub_right (E := x.E),projectionPerturb_odd x P hΓ,x.op_odd,neg_sub_neg,neg_sub])

def projectionPerturb_cycle := (projectionPerturb_path x hSL hSR P hm hΓ hG hK).fiber 1

theorem projectionPerturb_cycle_op : (projectionPerturb_cycle x hSL hSR P hm hΓ hG hK).op = projectionPerturb_operator x P := by
  change F+(((1:I):ℝ):ℂ) • (projectionPerturb_operator x P-F) = _
  rw [Set.Icc.coe_one,Complex.ofReal_one,one_smul,add_sub_cancel]

theorem projectionPerturb_cycle_toKK : (projectionPerturb_cycle x hSL hSR P hm hΓ hG hK).toKK = x.toKK := by
  let p := projectionPerturb_path x hSL hSR P hm hΓ hG hK
  have h0 : p.fiber 0 = x := x.withOp_eq (by change F+(((0:I):ℝ):ℂ) • (projectionPerturb_operator x P-F) = F; rw [Set.Icc.coe_zero,Complex.ofReal_zero,zero_smul,add_zero]) _ _ _ _
  exact (BanachCycle.toKK_eq_of_homotopy p.homotopy).symm.trans (congrArg BanachCycle.toKK h0)

end Bost.Lafforgue
