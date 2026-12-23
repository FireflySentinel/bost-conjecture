module

public import Bost.Almost.PairRetract
public import Bost.Almost.ScalarCovariance

@[expose] public section

noncomputable section
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
  (x : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) L)
  (M : BanachPair ℂ ℂ) (r : ScalarPairRetract x.E M)
  (hL : ∀ a y, x.E.left a y = a • y) (hR : ∀ a y, x.E.right a y = a • y)
  (hML : ∀ a y, M.left a y = a • y) (hMR : ∀ a y, M.right a y = a • y)
  (hSL : ∀ (a : ℂ) y, x.cov.left a y = a • y) (hSR : ∀ (a : ℂ) y, x.cov.right.representation a y = a • y)
  (V : WeightedPairedCovariance (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) L M)
  (hV : ∀ a, V.sourceOperator a = a • operatorId M)
  (hLi : ∀ g y, r.leftIn (V.group.leftAction.action g y) = x.cov.group.leftAction.action g (r.leftIn y))
  (hLo : ∀ g y, r.leftOut (x.cov.group.leftAction.action g y) = V.group.leftAction.action g (r.leftOut y))
  (hRi : ∀ g y, r.rightIn (V.group.rightAction.action g y) = x.cov.group.rightAction.action g (r.rightIn y))
  (hRo : ∀ g y, r.rightOut (x.cov.group.rightAction.action g y) = V.group.rightAction.action g (r.rightOut y))

local notation "P" => r.projection
local notation "Γ" => x.grading
local notation "F" => x.op
local notation "U" => x.cov.group
local notation "C" => r.compress

variable (hP : composeOperator (E := x.E) r.projection x.grading = composeOperator (E := x.E) x.grading r.projection)
  (hK : operatorId x.E-r.projection ∈ x.E.compactOperators)

include hSL hSR in
theorem retract_source_eq (a : ℂ) : x.cov.sourceOperator a = a • operatorId x.E := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro y
  · exact hSL a y
  · exact hSR a y

theorem retract_compose_projection_right (T : x.E.Operator) : C (composeOperator (E := x.E) T P) = C T := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro y
  · change r.leftOut (r.leftIn (r.leftOut (T.1 (r.leftIn y)))) = r.leftOut (T.1 (r.leftIn y)); rw [r.left_split]
  · change r.rightOut (T.2 (r.rightIn (r.rightOut (r.rightIn y)))) = r.rightOut (T.2 (r.rightIn y)); rw [r.right_split]

theorem retract_compose_projection_left (T : x.E.Operator) : C (composeOperator (E := x.E) P T) = C T := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro y
  · change r.leftOut (T.1 (r.leftIn (r.leftOut (r.leftIn y)))) = r.leftOut (T.1 (r.leftIn y)); rw [r.left_split]
  · change r.rightOut (r.rightIn (r.rightOut (T.2 (r.rightIn y)))) = r.rightOut (T.2 (r.rightIn y)); rw [r.right_split]

include hP in
theorem retract_grading_square : composeOperator (E := M) (C Γ) (C Γ) = operatorId M := by
  have hl (y : x.E.Left) : Γ.1 (r.leftIn (r.leftOut y)) = r.leftIn (r.leftOut (Γ.1 y)) :=
    congrArg (fun T : x.E.Operator => T.1 y) hP
  have hr (y : x.E.Right) : r.rightIn (r.rightOut (Γ.2 y)) = Γ.2 (r.rightIn (r.rightOut y)) :=
    congrArg (fun T : x.E.Operator => T.2 y) hP
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro y
  · change r.leftOut (Γ.1 (r.leftIn (r.leftOut (Γ.1 (r.leftIn y))))) = y
    rw [← hl,r.left_split]
    exact (congrArg r.leftOut (congrArg (fun T : x.E.Operator => T.1 (r.leftIn y)) x.grading_sq)).trans (r.left_split y)
  · change r.rightOut (Γ.2 (r.rightIn (r.rightOut (Γ.2 (r.rightIn y))))) = y
    rw [hr,r.right_split]
    exact (congrArg r.rightOut (congrArg (fun T : x.E.Operator => T.2 (r.rightIn y)) x.grading_sq)).trans (r.right_split y)

include hP in
theorem retract_op_odd : composeOperator (E := M) (C Γ) (C F) = -composeOperator (E := M) (C F) (C Γ) := by
  have hl (y : x.E.Left) : Γ.1 (r.leftIn (r.leftOut y)) = r.leftIn (r.leftOut (Γ.1 y)) :=
    congrArg (fun T : x.E.Operator => T.1 y) hP
  have hr (y : x.E.Right) : r.rightIn (r.rightOut (Γ.2 y)) = Γ.2 (r.rightIn (r.rightOut y)) :=
    congrArg (fun T : x.E.Operator => T.2 y) hP
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro y
  · change r.leftOut (F.1 (r.leftIn (r.leftOut (Γ.1 (r.leftIn y))))) = -r.leftOut (Γ.1 (r.leftIn (r.leftOut (F.1 (r.leftIn y)))))
    rw [← hl,r.left_split,hl,r.left_split,← map_neg]
    exact congrArg r.leftOut (congrArg (fun T : x.E.Operator => T.1 (r.leftIn y)) x.op_odd)
  · change r.rightOut (Γ.2 (r.rightIn (r.rightOut (F.2 (r.rightIn y))))) = -r.rightOut (F.2 (r.rightIn (r.rightOut (Γ.2 (r.rightIn y)))))
    rw [← hr,r.right_split,hr,r.right_split,← map_neg]
    exact congrArg r.rightOut (congrArg (fun T : x.E.Operator => T.2 (r.rightIn y)) x.op_odd)

include hSL hSR hL hR hML hMR hLi hLo hRi hRo hV in
theorem retract_defects : V.HasCompactDefects (C F) := by
  constructor
  · intro a
    rw [hV,compose_smul_left,compose_smul_right,compose_id_left,compose_id_right,sub_self]
    exact M.compactOperators.zero_mem
  · intro g a
    have h := x.defects.localizedConjugate g 1
    rw [retract_source_eq x hSL hSR,one_smul,compose_id_right] at h
    rw [r.compress_translate U V.group hLi hLo hRi hRo,hV,compose_smul_right,compose_id_right,← map_sub]
    exact M.compactOperators.smul_mem _ (r.compress_compact hL hR hML hMR _ h)
  · intro a
    have h := x.defects.continuous_localizedConjugate 1
    rw [retract_source_eq x hSL hSR,one_smul] at h
    have hc : Continuous fun g => (U).translate g F-F := h.congr fun _ => compose_id_right _
    refine ((C).continuous.comp hc).const_smul a |>.congr (fun g => ?_)
    change a • C ((U).translate g F-F) = _
    rw [r.compress_translate U V.group hLi hLo hRi hRo,hV,compose_smul_right,compose_id_right,map_sub]

include hSL hSR hL hR hML hMR hK hV in
theorem retract_square (a : ℂ) : composeOperator (E := M) (composeOperator (E := M) (C F) (C F)-operatorId M) (V.sourceOperator a) ∈ M.compactOperators := by
  have h := x.square 1
  rw [retract_source_eq x hSL hSR,one_smul,compose_id_right] at h
  have hh : composeOperator (E := x.E) F (composeOperator (E := x.E) P F)-operatorId x.E =
      (composeOperator (E := x.E) F F-operatorId x.E)-composeOperator (E := x.E) F (composeOperator (E := x.E) (operatorId x.E-P) F) := by
    apply Prod.ext
    · change F.1*(P.1*F.1)-1 = (F.1*F.1-1)-F.1*((1-P.1)*F.1)
      noncomm_ring
    · change F.2*(P.2*F.2)-1 = (F.2*F.2-1)-F.2*((1-P.2)*F.2)
      noncomm_ring
  have hk : (composeOperator (E := x.E) F F-operatorId x.E)-composeOperator (E := x.E) F (composeOperator (E := x.E) (operatorId x.E-P) F) ∈ x.E.compactOperators :=
    x.E.compactOperators.sub_mem h (compose_compact_left x.op_module (compose_compact_right x.op_module hK))
  rw [hV,compose_smul_right (E := M),compose_id_right (E := M),r.compress_compose F F,← r.compress_id,← map_sub]
  exact M.compactOperators.smul_mem a (r.compress_compact hL hR hML hMR _ (hh.symm ▸ hk))

def retractCycle : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) L where
  E := M
  cov := V
  dense_left := scalar_dense_left M hML
  dense_right := scalar_dense_right M hMR
  grading := C Γ
  grading_module := r.compress_module hML hMR _ x.grading_module
  grading_sq := retract_grading_square x M r hP
  grading_source a := by rw [hV,compose_smul_left,compose_smul_right,compose_id_left,compose_id_right]
  grading_translate g := by rw [r.compress_translate U V.group hLi hLo hRi hRo,x.grading_translate]
  op := C F
  op_module := r.compress_module hML hMR _ x.op_module
  op_odd := retract_op_odd x M r hP
  defects := retract_defects x M r hL hR hML hMR hSL hSR V hV hLi hLo hRi hRo
  square := retract_square x M r hL hR hML hMR hSL hSR V hV hK

end Bost.Lafforgue
