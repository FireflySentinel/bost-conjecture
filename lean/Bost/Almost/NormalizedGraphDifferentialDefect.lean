module

public import Bost.Almost.NormalizedGraphPhase

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap
open scoped unitInterval

namespace Bost.Lafforgue.Dirac.NormalizedGraphData

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : NormalizedGraphData (E:=E) (G:=G))

def differential : E→L[ℂ] E := D.F*(1-D.K)

def contraction : E→L[ℂ] E := D.F*D.K

omit [IsTopologicalGroup G] in
theorem differential_graphComm_eq (g : G) : D.differential*D.graphAction g-D.graphAction g*D.differential =
    normalizedGraphDerivativeDefect D.K D.F D.ambientAction D.graphAction g-(D.graphAction g-D.ambientAction g)*D.differential := by
  unfold differential normalizedGraphDerivativeDefect
  noncomm_ring

omit [IsTopologicalGroup G] in
theorem differential_graphComm_compact (g : G) : IsCompactOperator (D.differential*D.graphAction g-D.graphAction g*D.differential) := by
  rw [D.differential_graphComm_eq]
  exact (D.derivativeCompact g).sub (isCompactOperator_mul_right (D.graphDifference_compact g) _)

theorem differential_graphComm_continuous : Continuous fun g => D.differential*D.graphAction g-D.graphAction g*D.differential :=
  (D.derivativeContinuous.sub (D.graphDifference_continuous.mul continuous_const)).congr fun g => (D.differential_graphComm_eq g).symm

theorem graphAction_star_strong (x : E) : Continuous fun g => star (D.graphAction g) x := by
  have hB : Continuous fun g => star (D.baseAction g) x := by
    refine ((D.base_strong x).comp continuous_inv).congr fun g => ?_
    change D.baseAction g⁻¹ x=star (D.baseAction g) x
    rw [← D.base_unitary g,star_star]
  have hA := D.ambientContinuous.star.clm_apply (continuous_const (y:=x))
  have hG := D.graphDifference_continuous.star.clm_apply (continuous_const (y:=x))
  refine ((hB.add hA).add hG).congr fun g => ?_
  change star (D.baseAction g) x+star (D.ambientAction g-D.baseAction g) x+star (D.graphAction g-D.ambientAction g) x=star (D.graphAction g) x
  rw [star_sub,star_sub,sub_apply,sub_apply]
  abel

def differential_graphTranslateDefect (g : G) : E→L[ℂ] E := D.graphAction g*D.differential*D.graphAction g⁻¹-D.differential

omit [IsTopologicalGroup G] in
theorem differential_graphTranslateDefect_eq (g : G) : D.differential_graphTranslateDefect g =
    -(D.differential*D.graphAction g-D.graphAction g*D.differential)*D.graphAction g⁻¹ := by
  unfold differential_graphTranslateDefect
  rw [neg_sub,sub_mul,mul_assoc D.differential,← map_mul,mul_inv_cancel,map_one,mul_one]

omit [IsTopologicalGroup G] in
theorem differential_graphTranslateDefect_compact (g : G) : IsCompactOperator (D.differential_graphTranslateDefect g) := by
  rw [D.differential_graphTranslateDefect_eq]
  exact isCompactOperator_mul_right (D.differential_graphComm_compact g).neg _

theorem differential_graphTranslateDefect_continuous : Continuous D.differential_graphTranslateDefect := by
  have h : Continuous fun g => -(D.differential*D.graphAction g-D.graphAction g*D.differential)*D.graphAction g⁻¹ :=
    compactFamily_mul_strongStar_continuous _ _ D.differential_graphComm_continuous.neg (fun g => (D.differential_graphComm_compact g).neg)
      D.C (fun g => D.graphBound g⁻¹) (fun x => (D.graphAction_star_strong x).comp continuous_inv)
  exact h.congr fun g => (D.differential_graphTranslateDefect_eq g).symm

end Bost.Lafforgue.Dirac.NormalizedGraphData
