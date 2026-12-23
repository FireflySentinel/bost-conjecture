module

public import Bost.Almost.CliffordRadialBound
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Bost.Lafforgue.Poincare.EquivariantWeightMultiplier

@[expose] public noncomputable section

open Bost.Lafforgue.Dirac ContinuousLinearMap Set Filter
open scoped InnerProductSpace Topology

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local instance radialTransportComplete : CompleteSpace V := FiniteDimensional.complete ℝ V

omit [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_pt_L (g : Q) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.pt_L g) := by
  have h₁ := C.contDiff_frame.comp (C.contDiff_smul g⁻¹)
  have h₂ := (C.contDiff_smul g⁻¹).fderiv_right (m:=((⊤ : ℕ∞):WithTop ℕ∞)) (by simp)
  exact h₁.clm_comp (h₂.clm_comp C.contDiff_frame_symm)

omit [MeasurableSpace V] [BorelSpace V] in
theorem exists_pt_L_fderiv_zero_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ g : Q, ‖fderiv ℝ (C.pt_L g) 0‖ ≤ B := by
  obtain ⟨B,hB⟩ := C.frame_fderiv_smul_lip
  refine ⟨max B 0,le_max_right _ _,fun g => ?_⟩
  apply norm_fderiv_le_of_lip' ℝ (le_max_right B 0)
  filter_upwards [Metric.ball_mem_nhds (0:V) one_pos] with x hx
  have hx' : ‖x‖ ≤ 1 := by
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact hx.le
  have h := hB g⁻¹ x hx'
  have hz : C.pt_L g 0 = (C.frame (g⁻¹ • (0:V)) : V →L[ℝ] V).comp
      (fderiv ℝ (fun y : V => g⁻¹ • y) 0) := by
    unfold pt_L
    rw [C.frame_zero]
    rfl
  rw [sub_zero,hz]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg _))

omit [MeasurableSpace V] [BorelSpace V] in
include C in
theorem norm_fderiv_action_zero_le (g : Q) (v : V) :
    ‖fderiv ℝ (fun x : V => g • x) 0 v‖ ≤ ‖v‖ := by
  let A := C.frame (g • (0:V))
  have h := C.norm_frame_fderiv_smul g 0 v
  rw [C.frame_zero] at h
  change ‖A (fderiv ℝ (fun x : V => g • x) 0 v)‖=‖v‖ at h
  let w := A (fderiv ℝ (fun x : V => g • x) 0 v)
  have hw : A.symm w=fderiv ℝ (fun x : V => g • x) 0 v := A.symm_apply_apply _
  rw [← hw]
  exact ((A.symm : V →L[ℝ] V).le_opNorm w).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (C.norm_frame_symm_le _)).trans_eq h)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_cliffordRadialVector_le_one (x : V) : ‖cliffordRadialVector x‖ ≤ 1 := by
  rw [cliffordRadialVector,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (radialRho_pos x).le),
    inv_mul_eq_div,div_le_one (radialRho_pos x)]
  exact radialRho_norm_le x

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_cliffordRadialVector : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordRadialVector (V:=V)) :=
  ((Chart.contDiff_rhoP (V := V)).inv (fun x => (radialRho_pos x).ne')).smul contDiff_id

def transportedRadialVector (g : Q) (x : V) : V :=
  (adjoint (C.pt_L g x)) (cliffordRadialVector (g⁻¹ • x))

omit [MeasurableSpace V] [BorelSpace V] in
theorem transportedRadialVector_pullback (g : Q) (x : V) :
    C.transportedRadialVector g x = (C.tangentPullback g x).symm (cliffordRadialVector (g⁻¹ • x)) := by
  change (adjoint (C.tangentPullback g x : V →L[ℝ] V)) _ = _
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem norm_transportedRadialVector_le (g : Q) (x : V) : ‖C.transportedRadialVector g x‖ ≤ 1 := by
  rw [C.transportedRadialVector_pullback,(C.tangentPullback g x).symm.norm_map]
  exact norm_cliffordRadialVector_le_one _

omit [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_transportedRadialVector (g : Q) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.transportedRadialVector g) := by
  let A := (adjoint (𝕜:=ℝ) (E:=V) (F:=V)).toContinuousLinearMap
  exact (A.contDiff.comp (C.contDiff_pt_L g)).clm_apply
    (contDiff_cliffordRadialVector.comp (C.contDiff_smul g⁻¹))

omit [MeasurableSpace V] [BorelSpace V] in
theorem exists_transportedRadialVector_fderiv_zero_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : Q, ∀ v : V, ‖fderiv ℝ (C.transportedRadialVector g) 0 v‖ ≤ B*‖v‖ := by
  obtain ⟨B,hB,hL⟩ := C.exists_pt_L_fderiv_zero_bound
  refine ⟨B+2,by positivity,fun g v => ?_⟩
  let A := (adjoint (𝕜:=ℝ) (E:=V) (F:=V)).toContinuousLinearMap
  let R : V → V →L[ℝ] V := fun x => adjoint (C.pt_L g x)
  let u : V → V := fun x => cliffordRadialVector (g⁻¹ • x)
  have hR := (A.contDiff.comp (C.contDiff_pt_L g)).differentiable (by simp) 0
  have hu := (contDiff_cliffordRadialVector.comp (C.contDiff_smul g⁻¹)).differentiable (by simp) 0
  have h := congrArg (fun T : V →L[ℝ] V => T v) (fderiv_clm_apply hR hu)
  have he : fderiv ℝ (C.transportedRadialVector g) 0 v =
      R 0 (fderiv ℝ u 0 v)+(fderiv ℝ R 0 v) (u 0) := h
  rw [he]
  have h₁ : ‖R 0 (fderiv ℝ u 0 v)‖ ≤ 2*‖v‖ := by
    have hRu (w : V) : ‖R 0 w‖=‖w‖ := by
      change ‖(adjoint (C.tangentPullback g 0 : V →L[ℝ] V)) w‖=_
      rw [LinearIsometryEquiv.adjoint_eq_symm]
      exact (C.tangentPullback g 0).symm.norm_map w
    rw [hRu]
    have hcomp := fderiv_comp (0:V) (contDiff_cliffordRadialVector.differentiable (by simp) (g⁻¹ • (0:V)))
      ((C.contDiff_smul g⁻¹).differentiable (by simp) 0)
    have hcomp' := congrArg (fun T : V →L[ℝ] V => T v) hcomp
    change fderiv ℝ u 0 v =
      fderiv ℝ cliffordRadialVector (g⁻¹ • (0:V)) (fderiv ℝ (fun x : V => g⁻¹ • x) 0 v) at hcomp'
    rw [hcomp']
    exact (norm_fderiv_cliffordRadialVector_apply_le _ _).trans
      (mul_le_mul_of_nonneg_left (C.norm_fderiv_action_zero_le g⁻¹ v) (by norm_num))
  have h₂ : ‖(fderiv ℝ R 0 v) (u 0)‖ ≤ B*‖v‖ := by
    have hcomp := (A.hasFDerivAt.comp (0:V) ((C.contDiff_pt_L g).differentiable (by simp) 0).hasFDerivAt).fderiv
    have hcomp' := congrArg (fun T : V →L[ℝ] (V →L[ℝ] V) => T v) hcomp
    change fderiv ℝ R 0 v = adjoint (fderiv ℝ (C.pt_L g) 0 v) at hcomp'
    rw [hcomp']
    refine (le_opNorm _ _).trans ?_
    rw [(adjoint (𝕜:=ℝ) (E:=V) (F:=V)).norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_cliffordRadialVector_le_one _)).trans
      (((fderiv ℝ (C.pt_L g) 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hL g) (norm_nonneg _)))
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Bost.Lafforgue.Chart
