module

public import Bost.Lafforgue.Poincare.EquivariantMultiplierGraph
public import Bost.Lafforgue.Poincare.EquivariantGraphCompact

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem pointField_compact_Jform_left {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P) {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ y, R < ‖y‖ → ‖P y‖ ≤ ε) :
    IsCompactOperator ((C.pointFieldOp P hP hB hPb).comp (C.JformOp hz)) := by
  let M : C.wLp s p →L[ℂ] C.wLp s p := C.pointFieldOp P hP hB hPb
  let J := C.JformOp hz
  let A : Set (C.wLp s p →L[ℂ] C.wLp s p) := {T | IsCompactOperator T}
  have hA : IsClosed A := isClosed_setOfPred_isCompactOperator
  have h : M.comp J ∈ closure A := Metric.mem_closure_iff.2 fun ε hε => by
    let δ := ε/(2*(‖J‖+1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨R,hR⟩ := hfar δ hδ
    let T := M.comp ((C.restrictWOp R).comp J)
    refine ⟨T,(C.JformOp_local_compact hz R).clm_comp M,?_⟩
    rw [dist_eq_norm]
    have hsmall := C.pointFieldOp_small_far (s := s) (p := p) P hP hB hPb R δ hδ.le hR
    have he : M.comp J-T = (M-M.comp (C.restrictWOp R)).comp J := by ext f; simp [T]
    rw [he]
    refine ((M-M.comp (C.restrictWOp R)).opNorm_comp_le J).trans_lt ?_
    refine (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)).trans_lt ?_
    dsimp [δ]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg J]
  rw [hA.closure_eq] at h
  exact h

theorem pointField_compact_Jform_right {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P) {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ y, R < ‖y‖ → ‖P y‖ ≤ ε) :
    IsCompactOperator ((C.JformOp hz).comp (C.pointFieldOp P hP hB hPb)) := by
  let M : C.wLp s p →L[ℂ] C.wLp s p := C.pointFieldOp P hP hB hPb
  let J := C.JformOp hz
  let A : Set (C.wLp s p →L[ℂ] C.wLp s p) := {T | IsCompactOperator T}
  have hA : IsClosed A := isClosed_setOfPred_isCompactOperator
  have h : J.comp M ∈ closure A := Metric.mem_closure_iff.2 fun ε hε => by
    let δ := ε/(2*(‖J‖+1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨R,hR⟩ := hfar δ hδ
    let T := (J.comp (C.restrictWOp R)).comp M
    refine ⟨T,(C.JformOp_input_compact hz R).comp_clm M,?_⟩
    rw [dist_eq_norm]
    have hsmall := C.pointFieldOp_small_far (s := s) (p := p) P hP hB hPb R δ hδ.le hR
    have hcomm := C.pointFieldOp_comm_restrict (s := s) (p := p) P hP hB hPb R
    have he : J.comp M-T = J.comp (M-M.comp (C.restrictWOp R)) := by
      ext f
      have hh := DFunLike.congr_fun hcomm f
      change M (C.restrictWOp R f) = C.restrictWOp R (M f) at hh
      simp only [T,sub_apply,ContinuousLinearMap.comp_apply,map_sub,hh]
      exact Filter.EventuallyEq.rfl
    rw [he]
    refine (J.opNorm_comp_le _).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left hsmall (norm_nonneg _)).trans_lt ?_
    dsimp [δ]
    rw [mul_comm ‖J‖,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg J]
  rw [hA.closure_eq] at h
  exact h

theorem wedgeMulOp_Jform_compact_left {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (β : V → V →L[ℝ] ℝ) (hβ : Continuous β) {B : ℝ} (hB : 0 ≤ B)
    (hBb : ∀ x, ‖(β x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ B)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ y, R < ‖y‖ → ‖(β y).comp ((C.frame y).symm : V →L[ℝ] V)‖ ≤ ε) :
    IsCompactOperator ((C.wedgeMulOp β hβ hB hBb).comp (C.JformOp hz)) := by
  unfold wedgeMulOp
  apply C.pointField_compact_Jform_left hz
  intro ε hε
  let K := Classical.choose C.wedgeField_bound
  have hK := (Classical.choose_spec C.wedgeField_bound).1
  let δ := ε/(K+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨R,hR⟩ := hfar δ hδ
  refine ⟨R,fun y hy => ((Classical.choose_spec C.wedgeField_bound).2 β y).trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (hR y hy) hK
  refine h.trans ?_
  dsimp [δ,K]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

theorem wedgeMulOp_Jform_compact_right {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (β : V → V →L[ℝ] ℝ) (hβ : Continuous β) {B : ℝ} (hB : 0 ≤ B)
    (hBb : ∀ x, ‖(β x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ B)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ y, R < ‖y‖ → ‖(β y).comp ((C.frame y).symm : V →L[ℝ] V)‖ ≤ ε) :
    IsCompactOperator ((C.JformOp hz).comp (C.wedgeMulOp β hβ hB hBb)) := by
  unfold wedgeMulOp
  apply C.pointField_compact_Jform_right hz
  intro ε hε
  let K := Classical.choose C.wedgeField_bound
  have hK := (Classical.choose_spec C.wedgeField_bound).1
  let δ := ε/(K+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨R,hR⟩ := hfar δ hδ
  refine ⟨R,fun y hy => ((Classical.choose_spec C.wedgeField_bound).2 β y).trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (hR y hy) hK
  refine h.trans ?_
  dsimp [δ,K]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

end Chart

end Bost.Lafforgue
