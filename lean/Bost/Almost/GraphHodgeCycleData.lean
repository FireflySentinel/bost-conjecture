module

public import Bost.Almost.NormalizedGraphDifferentialCycle

@[expose] public noncomputable section

open Set Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (DL DR : NormalizedGraphData (E:=E) (G:=G))
  (len : ContinuousLength G) (hproper : ∀ r : ℝ, IsCompact {g : G | len g≤r})
  (hD : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1)
  (Γ : E→L[ℂ] E)

structure GraphHodgeCycleData where
  grading_pair : ∀ t : I, star Γ*(hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t)=(hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t)*Γ
  grading_sq : Γ*Γ=1
  left_grade_action : ∀ t g, DL.interpolatedOp t g*Γ*DL.interpolatedOp t g⁻¹=Γ
  right_grade_action : ∀ t g, DR.interpolatedOp t g*Γ*DR.interpolatedOp t g⁻¹=Γ
  left_phase_odd : DL.F*Γ= -(Γ*DL.F)
  right_phase_odd : Γ*DR.F= -(DR.F*Γ)
  commute_weight : Commute (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K))
  phase_pair : ∀ t : I, star DL.F*(hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t)=(hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t)*DR.F
  left_phase_sq : IsCompactOperator (↑(DL.F*DL.F-1) : E→E)
  right_phase_sq : IsCompactOperator (↑(DR.F*DR.F-1) : E→E)
  differential_pair : star DL.differential*(hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) 0)=(hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) 0)*DR.differential
  left_diff_odd : DL.differential*Γ= -(Γ*DL.differential)
  right_diff_odd : Γ*DR.differential= -(DR.differential*Γ)
  left_diff_sq : DL.differential*DL.differential=0
  right_diff_sq : DR.differential*DR.differential=0
  left_contraction_sq : DL.contraction*DL.contraction=0
  right_contraction_sq : DR.contraction*DR.contraction=0

namespace GraphHodgeCycleData

variable {DL DR Γ}
  (H : GraphHodgeCycleData DL DR Γ)

def fiber (t : I) :=
  normalizedGraphFiberCycle DL DR len hproper hD Γ Γ H.grading_pair H.grading_sq H.grading_sq H.left_grade_action H.right_grade_action
    H.left_phase_odd H.right_phase_odd H.commute_weight H.phase_pair H.left_phase_sq H.right_phase_sq t

def homotopy : BanachHomotopy (H.fiber len hproper hD 0) (H.fiber len hproper hD 1) :=
  normalizedGraphFieldHomotopy DL DR len hproper hD Γ Γ H.grading_pair H.grading_sq H.grading_sq H.left_grade_action H.right_grade_action
    H.left_phase_odd H.right_phase_odd H.commute_weight H.phase_pair H.left_phase_sq H.right_phase_sq

def differential : (H.fiber len hproper hD 0).E.Operator :=
  normalizedFiberOperator DL DR len hproper hD DL.differential DR.differential 0

def contraction : (H.fiber len hproper hD 0).E.Operator :=
  normalizedFiberOperator DL DR len hproper hD DL.contraction DR.contraction 0

theorem differential_inD : (H.fiber len hproper hD 0).InD (H.differential len hproper hD) :=
  normalizedDifferentialInD DL DR len hproper hD H.commute_weight H.differential_pair Γ Γ H.grading_pair H.grading_sq H.grading_sq
    H.left_grade_action H.right_grade_action H.left_phase_odd H.right_phase_odd H.phase_pair H.left_phase_sq H.right_phase_sq
    H.left_diff_odd H.right_diff_odd

theorem differential_sq : composeOperator (H.differential len hproper hD) (H.differential len hproper hD)=0 :=
  normalizedGraph_differential_square DL DR len hproper hD H.left_diff_sq H.right_diff_sq

theorem contraction_sq : composeOperator (H.contraction len hproper hD) (H.contraction len hproper hD)=0 :=
  normalizedGraph_contraction_square DL DR len hproper hD H.left_contraction_sq H.right_contraction_sq

theorem op_eq : (H.fiber len hproper hD 0).op=H.differential len hproper hD+H.contraction len hproper hD :=
  normalizedGraph_differential_add_contraction DL DR len hproper hD H.commute_weight Γ Γ H.grading_pair H.grading_sq H.grading_sq
    H.left_grade_action H.right_grade_action H.left_phase_odd H.right_phase_odd H.phase_pair H.left_phase_sq H.right_phase_sq

theorem source (t : I) (a : ℂ) : (H.fiber len hproper hD t).cov.sourceOperator a=a • operatorId (H.fiber len hproper hD t).E := rfl

theorem compare_contraction (J : (H.fiber len hproper hD 0).E.Operator)
    (hJ : (H.fiber len hproper hD 0).InE (H.differential len hproper hD) J) :
    let x := H.fiber len hproper hD 0
    let d := H.differential len hproper hD
    let hD' := H.differential_inD len hproper hD
    let hsq : Negligible x.cov (composeOperator d d) := (H.differential_sq len hproper hD).symm ▸ negligible_zero x.cov
    (x.ofE d (composeOperator J (composeOperator d J)) hD' hsq (hJ.tst hD' hsq) (tst_sq hD' hsq hJ)).toKK=(H.fiber len hproper hD 1).toKK := by
  dsimp only
  exact (canonicalContraction_compare (H.fiber len hproper hD 0) (H.source len hproper hD 0)
    (H.differential len hproper hD) (H.contraction len hproper hD) (H.differential_inD len hproper hD)
    (H.op_eq len hproper hD) (H.differential_sq len hproper hD) (H.contraction_sq len hproper hD) J hJ).trans
    (BanachCycle.toKK_eq_of_homotopy (H.homotopy len hproper hD))

end GraphHodgeCycleData
end Bost.Lafforgue.Dirac
