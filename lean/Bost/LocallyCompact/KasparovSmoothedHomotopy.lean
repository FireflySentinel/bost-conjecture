module

public import Bost.LocallyCompact.KasparovAveragingCompact
public import Bost.LocallyCompact.KasparovContinuousOperatorPath

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped unitInterval

namespace Bost.Analytic.ContinuousKasparovCycle

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(I,B)]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} (c : ContinuousKasparovCycle α β)
    [c.E.StronglyContinuous] [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsMulLeftInvariant μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

theorem continuous_operator_interpolation {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {T U : X → V} (hT : Continuous T) (hU : Continuous U)
    {r : X × Y → ℂ} (hr : Continuous r) :
    Continuous fun z : X × Y => T z.1 + r z • (U z.1 - T z.1) :=
  (hT.comp continuous_fst).add (hr.smul ((hU.sub hT).comp continuous_fst))

def haarSmoothedHomotopy (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) :
    ContinuousKasparovHomotopy c (c.haarSmoothedCycle μ w hw) := by
  let : Ring ↥c.E.hilbert.adjointable := c.E.hilbert.adjointableRing
  let d := c.haarSmoothedCycle μ w hw
  let F : c.E.hilbert.adjointable := c.operator
  let H : c.E.hilbert.adjointable := d.operator
  let D : c.E.hilbert.adjointable := H - F
  have hd : c.grading * H = -(H * c.grading) := d.operator_odd
  have ho : c.grading * D = -(D * c.grading) := operatorOdd_sub c.grading H F hd c.operator_odd
  have hl := c.mul_averageOperatorL1_sub_mem_compact μ w hw
  have hr := c.averageOperatorL1_sub_mul_mem_compact μ w hw
  let P := c.toKasparovCycle.locallyCompactPerturbationPath D ho hl hr
  have hb : ∀ a, Continuous fun z : G × I =>
      (c.E.translateMap z.1 (P z.2).val.val - (P z.2).val.val)*c.representation a := by
    intro a
    let T (g : G) := (c.E.translateMap g F.val - F.val)*c.representation a
    let U (g : G) := (c.E.translateMap g H.val - H.val)*c.representation a
    have hT : Continuous T := c.continuous_equivariance_defect a
    have hU : Continuous U := d.continuous_equivariance_defect a
    let r (z : G × I) : ℂ := (z.2.val : ℝ)
    have hr' : Continuous r := Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
    let V := c.E.hilbert.V
    let : NormedAddCommGroup (V →L[ℂ] V) := ContinuousLinearMap.toNormedAddCommGroup
    refine (continuous_operator_interpolation (V := V →L[ℂ] V) hT hU hr').congr ?_
    intro z
    change T z.1 + r z • (U z.1 - T z.1) =
      (c.E.translateMap z.1 (F.val + r z • (H.val-F.val)) - (F.val + r z • (H.val-F.val))) * c.representation a
    simp only [T,U,map_add,map_smul,map_sub,sub_mul,add_mul,smul_mul_assoc,smul_sub]
    abel
  let Q := c.realizeContinuousOperatorPath P hb
  refine ⟨Q, ?_, ?_⟩
  · change KasparovFiberEvaluation (c.toKasparovCycle.realizeOperatorHomotopy P) 0 c.toKasparovCycle
    have h := c.toKasparovCycle.realizeOperatorEvaluation P 0
    simpa only [P.source, KasparovCycle.ofOperator_operatorPoint] using h
  · have h := c.toKasparovCycle.realizeOperatorEvaluation P 1
    have hD : F+D = H := by
      change F+(H-F) = H
      rw [add_comm F, sub_add_cancel]
    let H' : c.toKasparovCycle.Operator := ⟨H, d.operator_odd, d.compact_commutator,
      d.compact_square, d.compact_adjoint, d.compact_equivariance⟩
    have hP : P 1 = H' := by
      rw [P.target]
      exact Subtype.ext hD
    have hQ : c.toKasparovCycle.ofOperator (P 1) = d.toKasparovCycle := by
      rw [hP]
      rfl
    exact hQ ▸ h

end Bost.Analytic.ContinuousKasparovCycle
