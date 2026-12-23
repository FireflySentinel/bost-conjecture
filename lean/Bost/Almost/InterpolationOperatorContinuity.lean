module

public import Bost.Almost.InterpolationCompact

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap Bost.Analytic
open scoped unitInterval

namespace Bost.Lafforgue.InterpolationPair

variable {X Y G : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [Group G] [TopologicalSpace G] {L : ContinuousLength G}
    {DL : InterpolationSide (E:=X) L} {DR : InterpolationSide (E:=Y) L}
    (P : InterpolationPair DL DR)

variable {Z : Type*} [TopologicalSpace Z]
    (A : Z → P.fieldPair.toBanachPair.Operator)
    (S : I × Z → X →L[ℂ] X) (T : I × Z → Y →L[ℂ] Y)
    (hA : ∀ z, P.fieldPair.Evaluates (A z) (fun t => P.operatorAt t (S (t,z)) (T (t,z))))
    (hS : Continuous S) (hT : Continuous T)

include hA hS hT in
theorem sectionOperator_param_continuous : Continuous A := by
  apply continuous_iff_continuousAt.mpr
  intro z₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := max DL.actionBound DR.actionBound
  have hC : 0 ≤ C := DL.actionBound_nonneg.trans (le_max_left _ _)
  let δ := ε/(2*(C+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : ∀ᶠ z in 𝓝 z₀, ∀ t : I, ‖S (t,z)-S (t,z₀)‖ ≤ δ ∧ ‖T (t,z)-T (t,z₀)‖ ≤ δ := by
    have hu : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ (Set.univ : Set I), ‖S (t,z)-S (t,z₀)‖ < δ ∧ ‖T (t,z)-T (t,z₀)‖ < δ := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro t _
      have hSc : Continuous (fun w : Z × I => ‖S (w.2,w.1)-S (w.2,z₀)‖) :=
        ((hS.comp (continuous_snd.prodMk continuous_fst)).sub (hS.comp (continuous_snd.prodMk continuous_const))).norm
      have hTc : Continuous (fun w : Z × I => ‖T (w.2,w.1)-T (w.2,z₀)‖) :=
        ((hT.comp (continuous_snd.prodMk continuous_fst)).sub (hT.comp (continuous_snd.prodMk continuous_const))).norm
      exact (hSc.continuousAt.eventually_lt (continuous_const.continuousAt) (by simpa using hδ)).and
        (hTc.continuousAt.eventually_lt (continuous_const.continuousAt) (by simpa using hδ))
    exact hu.mono fun z hz t => ⟨(hz t (mem_univ _)).1.le,(hz t (mem_univ _)).2.le⟩
  filter_upwards [he] with z hz
  rw [dist_eq_norm]
  refine (((hA z).sub (hA z₀)).norm_le (show 0 ≤ ε/2 by positivity) fun t => ?_).trans_lt (half_lt_self hε)
  have hr : ‖((S (t,z)-S (t,z₀),T (t,z)-T (t,z₀)) : (P.ambientPair t).Operator)‖ ≤ δ := by
    rw [Prod.norm_def,max_le_iff]
    exact hz t
  have hOp : P.operatorAt t (S (t,z)) (T (t,z))-P.operatorAt t (S (t,z₀)) (T (t,z₀)) =
      P.pairOperatorAt t (S (t,z)-S (t,z₀),T (t,z)-T (t,z₀)) := by
    change P.pairOperatorAt t (S (t,z),T (t,z))-P.pairOperatorAt t (S (t,z₀),T (t,z₀)) = _
    rw [← map_sub]
    rfl
  rw [hOp]
  calc
    _ ≤ C*‖((S (t,z)-S (t,z₀),T (t,z)-T (t,z₀)) : (P.ambientPair t).Operator)‖ := P.pairOperatorAt_norm t _
    _ ≤ (C+1)*δ := mul_le_mul (by linarith) hr (norm_nonneg _) (by linarith)
    _ = ε/2 := by dsimp [δ]; field_simp [show C+1≠0 by linarith]

end Bost.Lafforgue.InterpolationPair
