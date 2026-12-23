module

public import Bost.Almost.InterpolationSide
public import Bost.Almost.GraphInterpolationRepresentation
public import Bost.Almost.GraphNormalizedCompact

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap Bost.Analytic
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

structure NormalizedGraphData where
  K : E →L[ℂ] E
  F : E →L[ℂ] E
  W : E →L[ℂ] E
  kernel_sq : K*K=K
  kernel_selfAdjoint : IsSelfAdjoint K
  weight_commute : Commute W K
  phase_sq_kernelComplement : F*F*(1-K)=1-K
  graphWeight_nonneg : 0 ≤ K+W*(1-K)
  graphWeight_injective : Function.Injective (↑(K+W*(1-K)) : E → E)
  baseAction : G →* (E →L[ℂ] E)
  ambientAction : G →* (E →L[ℂ] E)
  graphAction : G →* (E →L[ℂ] E)
  weight_covariance : ∀ g, (K+W*(1-K))*graphAction g=ambientAction g*(K+W*(1-K))
  base_unitary : ∀ g, star (baseAction g⁻¹)=baseAction g
  base_strong : ∀ x, Continuous fun g => baseAction g x
  ambientCompact : ∀ g, IsCompactOperator (↑(ambientAction g-baseAction g) : E → E)
  ambientContinuous : Continuous fun g => ambientAction g-baseAction g
  phaseCompact : ∀ g, IsCompactOperator (↑(F*baseAction g-baseAction g*F) : E → E)
  phaseContinuous : Continuous fun g => F*baseAction g-baseAction g*F
  derivativeCompact : ∀ g, IsCompactOperator (↑(normalizedGraphDerivativeDefect K F ambientAction graphAction g) : E → E)
  derivativeContinuous : Continuous (normalizedGraphDerivativeDefect K F ambientAction graphAction)
  C : ℝ
  C_nonneg : 0 ≤ C
  ambientBound : ∀ g, ‖ambientAction g‖ ≤ C
  graphBound : ∀ g, ‖graphAction g‖ ≤ C

namespace NormalizedGraphData

variable (D : NormalizedGraphData (E:=E) (G:=G))

local notation "P" => (D.K+D.W*(1-D.K))

omit [IsTopologicalGroup G] in
theorem ambientAdjointDefect_eq (g : G) : star (D.ambientAction g⁻¹)-D.ambientAction g =
    star (D.ambientAction g⁻¹-D.baseAction g⁻¹)-(D.ambientAction g-D.baseAction g) := by rw [star_sub,D.base_unitary]; abel

omit [IsTopologicalGroup G] in
theorem ambientAdjointDefect_compact (g : G) : IsCompactOperator (star (D.ambientAction g⁻¹)-D.ambientAction g) := by
  rw [D.ambientAdjointDefect_eq]
  exact (compact_adjoint_of_compact (D.ambientCompact g⁻¹)).sub (D.ambientCompact g)

theorem ambientAdjointDefect_continuous : Continuous fun g => star (D.ambientAction g⁻¹)-D.ambientAction g :=
  (((D.ambientContinuous.comp continuous_inv).star).sub D.ambientContinuous).congr fun g => (D.ambientAdjointDefect_eq g).symm

omit [IsTopologicalGroup G] in
theorem ambientPhaseDefect_eq (g : G) : D.F*D.ambientAction g-D.ambientAction g*D.F =
    (D.F*D.baseAction g-D.baseAction g*D.F)+D.F*(D.ambientAction g-D.baseAction g)-(D.ambientAction g-D.baseAction g)*D.F := by noncomm_ring

omit [IsTopologicalGroup G] in
theorem ambientPhaseDefect_compact (g : G) : IsCompactOperator (D.F*D.ambientAction g-D.ambientAction g*D.F) := by
  rw [D.ambientPhaseDefect_eq]
  exact ((D.phaseCompact g).add (isCompactOperator_mul_left D.F (D.ambientCompact g))).sub
    (isCompactOperator_mul_right (D.ambientCompact g) D.F)

omit [IsTopologicalGroup G] in
theorem ambientPhaseDefect_continuous : Continuous fun g => D.F*D.ambientAction g-D.ambientAction g*D.F :=
  ((D.phaseContinuous.add (continuous_const.mul D.ambientContinuous)).sub (D.ambientContinuous.mul continuous_const)).congr
    fun g => (D.ambientPhaseDefect_eq g).symm

omit [IsTopologicalGroup G] in
theorem graphDifference_compact (g : G) : IsCompactOperator (D.graphAction g-D.ambientAction g) :=
  normalizedGraphFinalDefect_compact D.K D.F D.W D.kernel_sq D.kernel_selfAdjoint D.weight_commute D.phase_sq_kernelComplement
    D.ambientAction D.graphAction D.weight_covariance D.derivativeCompact D.ambientAdjointDefect_compact D.ambientPhaseDefect_compact g

theorem graphDifference_continuous : Continuous fun g => D.graphAction g-D.ambientAction g :=
  normalizedGraphFinalDefect_continuous D.K D.F D.W D.kernel_sq D.kernel_selfAdjoint D.weight_commute D.phase_sq_kernelComplement
    D.ambientAction D.graphAction D.weight_covariance D.derivativeContinuous D.ambientAdjointDefect_continuous D.ambientPhaseDefect_continuous

omit [IsTopologicalGroup G] in
theorem ambient_strong (x : E) : Continuous fun g => D.ambientAction g x :=
  ((D.base_strong x).add (D.ambientContinuous.clm_apply (continuous_const (y:=x)))).congr fun g => by
    change D.baseAction g x+(D.ambientAction g-D.baseAction g) x=D.ambientAction g x
    rw [sub_apply]
    abel

theorem graph_strong (x : E) : Continuous fun g => D.graphAction g x :=
  ((D.ambient_strong x).add (D.graphDifference_continuous.clm_apply (continuous_const (y:=x)))).congr fun g => by
    change D.ambientAction g x+(D.graphAction g-D.ambientAction g) x=D.graphAction g x
    rw [sub_apply]
    abel

def interpolationAction (t : I) : G →* (E ≃L[ℂ] E) :=
  graphInterpolationRepresentation P D.graphWeight_nonneg D.graphWeight_injective D.ambientAction D.graphAction D.weight_covariance t

omit [IsTopologicalGroup G] in
theorem interpolationAction_norm (t : I) (g : G) (x : E) : ‖D.interpolationAction t g x‖ ≤ (3*D.C)*‖x‖ := by
  change ‖graphActionInterp P D.ambientAction D.graphAction t g x‖ ≤ _
  refine ((graphActionInterp P D.ambientAction D.graphAction t g).le_opNorm x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h := graphActionInterp_norm P D.graphWeight_nonneg D.ambientAction D.graphAction t g
  linarith [D.ambientBound g,D.graphBound g]

theorem interpolationAction_strong (x : E) : Continuous fun z : I × G => D.interpolationAction z.1 z.2 x :=
  graphActionInterp_continuous P D.graphWeight_nonneg D.graphWeight_injective D.ambientAction D.graphAction D.ambient_strong
    D.graphDifference_compact D.graphDifference_continuous x

theorem interpolationAction_fixedStrong (t : I) (x : E) : Continuous fun g : G => D.interpolationAction t g x := by
  change Continuous fun g : G => (graphActionInterp P D.ambientAction D.graphAction t g) x
  have hc : Continuous fun g : G => (D.graphAction g-D.ambientAction g) x := D.graphDifference_continuous.clm_apply continuous_const
  refine (D.ambient_strong x |>.add ((graphWeightRatio P t).continuous.comp hc)).congr fun g => ?_
  rfl

def toInterpolationSide (L : ContinuousLength G) (hproper : ∀ R : ℝ, IsCompact {g : G | L g ≤ R}) :
    InterpolationSide (E:=E) L where
  action := D.interpolationAction
  coreAction := linearRepEquivHom D.graphAction
  emb := graphCoreEmbed P
  emb_action := graphInterpolationRepresentation_core P D.graphWeight_nonneg D.graphWeight_injective D.ambientAction D.graphAction D.weight_covariance
  actionBound := 3*D.C
  embBound := ‖P‖+‖1-P‖
  actionBound_nonneg := mul_nonneg (by norm_num) D.C_nonneg
  embBound_nonneg := add_nonneg (norm_nonneg _) (norm_nonneg _)
  action_bound := D.interpolationAction_norm
  coreAction_bound g x := by
    change ‖D.graphAction g x‖ ≤ _
    exact ((D.graphAction g).le_opNorm x).trans (mul_le_mul_of_nonneg_right (by linarith [D.graphBound g,D.C_nonneg]) (norm_nonneg _))
  emb_bound := graphCoreEmbed_norm P D.graphWeight_nonneg
  emb_continuous := graphCoreEmbed_strongContinuous P D.graphWeight_nonneg D.graphWeight_injective
  emb_dense := graphCoreEmbed_dense P D.graphWeight_nonneg D.graphWeight_injective
  action_continuous := D.interpolationAction_fixedStrong
  coreAction_continuous x := by
    change Continuous fun g => D.graphAction g x
    exact D.graph_strong x
  length_proper := hproper

end NormalizedGraphData
end Bost.Lafforgue.Dirac
