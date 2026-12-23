module

public import Bost.Almost.OrbitInterpolationCovariance
public import Bost.Almost.FieldCycle

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap Bost.Analytic
open scoped unitInterval ENNReal

namespace Bost.Lafforgue

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] (L : ContinuousLength G)

structure InterpolationSide where
  action : I → G →* (E ≃L[ℂ] E)
  coreAction : G →* (E ≃L[ℂ] E)
  emb : I → E →L[ℂ] E
  emb_action : ∀ t g x, action t g (emb t x)=emb t (coreAction g x)
  actionBound : ℝ
  embBound : ℝ
  actionBound_nonneg : 0 ≤ actionBound
  embBound_nonneg : 0 ≤ embBound
  action_bound : ∀ t g x, ‖action t g x‖ ≤ actionBound*‖x‖
  coreAction_bound : ∀ g x, ‖coreAction g x‖ ≤ actionBound*‖x‖
  emb_bound : ∀ t, ‖emb t‖ ≤ embBound
  emb_continuous : ∀ x, Continuous fun t => emb t x
  emb_dense : ∀ t, DenseRange (emb t)
  action_continuous : ∀ t x, Continuous fun g => action t g x
  coreAction_continuous : ∀ x, Continuous fun g => coreAction g x
  length_proper : ∀ R : ℝ, IsCompact {g : G | L g ≤ R}

namespace InterpolationSide

variable {L} (D : InterpolationSide (E := E) L)

abbrev Fiber (t : I) := ↥(orbitInterpolationFiber L D.action D.actionBound_nonneg D.action_bound t)

def iso (t : I) : E ≃L[ℂ] D.Fiber t :=
  WeightedAction.orbitNormEquiv L (D.action t) D.actionBound_nonneg (orbitInterpolation_growth L D.action D.actionBound_nonneg D.action_bound t)

abbrev field : BanachField I :=
  orbitInterpolationField L D.action D.coreAction D.emb D.emb_action D.actionBound_nonneg D.embBound_nonneg
    D.action_bound D.coreAction_bound D.emb_bound D.emb_continuous D.coreAction_continuous D.length_proper

def covariance : D.field.ActionData L :=
  orbitInterpolationActionData L D.action D.coreAction D.emb D.emb_action D.actionBound_nonneg D.embBound_nonneg
    D.action_bound D.coreAction_bound D.emb_bound D.emb_continuous D.coreAction_continuous D.length_proper D.action_continuous

theorem field_emb (t : I) (x : E) : D.field.emb t x = D.iso t (D.emb t x) := rfl

theorem field_emb_dense (t : I) : DenseRange (D.field.emb t) :=
  (D.iso t).surjective.denseRange.comp (D.emb_dense t) (D.iso t).continuous

omit [CompleteSpace E] in
theorem iso_norm (t : I) (x : E) : ‖D.iso t x‖ ≤ D.actionBound*‖x‖ :=
  orbitInterpolationEquiv_norm L D.action D.actionBound_nonneg D.action_bound t x

omit [CompleteSpace E] in
theorem iso_norm_lower (t : I) (x : E) : ‖x‖ ≤ ‖D.iso t x‖ :=
  WeightedAction.orbitNormEquiv_lower L (D.action t) D.actionBound_nonneg
    (orbitInterpolation_growth L D.action D.actionBound_nonneg D.action_bound t) x

omit [CompleteSpace E] in
theorem iso_symm_norm (t : I) (x : D.Fiber t) : ‖(D.iso t).symm x‖ ≤ ‖x‖ := by
  have h := D.iso_norm_lower t ((D.iso t).symm x)
  rwa [(D.iso t).apply_symm_apply] at h

def operatorAt (t : I) (T : E →L[ℂ] E) : D.field.Fiber t →L[ℂ] D.field.Fiber t :=
  (D.iso t).toContinuousLinearMap.comp (T.comp (D.iso t).symm.toContinuousLinearMap)

@[simp] theorem operatorAt_apply (t : I) (T : E →L[ℂ] E) (x : D.Fiber t) :
    D.operatorAt t T x = D.iso t (T ((D.iso t).symm x)) := rfl

theorem operatorAt_norm (t : I) (T : E →L[ℂ] E) : ‖D.operatorAt t T‖ ≤ D.actionBound*‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg D.actionBound_nonneg (norm_nonneg _))
  intro x
  calc
    _ ≤ D.actionBound*‖T ((D.iso t).symm x)‖ := D.iso_norm t _
    _ ≤ D.actionBound*(‖T‖*‖(D.iso t).symm x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) D.actionBound_nonneg
    _ ≤ (D.actionBound*‖T‖)*‖x‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (D.iso_symm_norm t x) (mul_nonneg D.actionBound_nonneg (norm_nonneg _))


theorem operatorAt_coreApprox (T : I → E →L[ℂ] E)
    (hT : ∀ x, Continuous fun z => T z x) {M : ℝ} (hM : 0 ≤ M) (hTb : ∀ z, ‖T z‖ ≤ M)
    (c : E) (z₀ : I) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : E, ∀ᶠ z in 𝓝 z₀, ‖D.operatorAt z (T z) (D.field.emb z c)-D.field.emb z d‖ < ε := by
  let δ := ε/(D.actionBound+1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity [D.actionBound_nonneg]
  obtain ⟨v,⟨d,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp (D.emb_dense z₀ (T z₀ (D.emb z₀ c))) δ hδ
  have hc : Continuous fun z => T z (D.emb z c) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply Metric.tendsto_nhds.mpr
    intro η hη
    have h₁ := Metric.tendsto_nhds.mp ((D.emb_continuous c).tendsto z) (η/(2*(M+1))) (by positivity)
    have h₂ := Metric.tendsto_nhds.mp ((hT (D.emb z c)).tendsto z) (η/2) (half_pos hη)
    filter_upwards [h₁,h₂] with w hw₁ hw₂
    rw [dist_eq_norm] at hw₁ hw₂ ⊢
    have he : T w (D.emb w c)-T z (D.emb z c) = T w (D.emb w c-D.emb z c)+(T w (D.emb z c)-T z (D.emb z c)) := by rw [map_sub]; abel
    rw [he]
    refine (norm_add_le _ _).trans_lt ?_
    have hn : ‖T w (D.emb w c-D.emb z c)‖ ≤ M*‖D.emb w c-D.emb z c‖ :=
      ((T w).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hTb w) (norm_nonneg _))
    have hm : M*‖D.emb w c-D.emb z c‖ < η/2 := by
      calc _ ≤ (M+1)*‖D.emb w c-D.emb z c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
           _ < (M+1)*(η/(2*(M+1))) := mul_lt_mul_of_pos_left hw₁ (by linarith)
           _ = η/2 := by field_simp
    linarith
  have hsmall : ‖T z₀ (D.emb z₀ c)-D.emb z₀ d‖ < δ := by rwa [dist_eq_norm] at hv
  have hn : Continuous fun z => ‖T z (D.emb z c)-D.emb z d‖ := (hc.sub (D.emb_continuous d)).norm
  have hnear := (hn.tendsto z₀).eventually (Iio_mem_nhds hsmall)
  refine ⟨d, hnear.mono (fun z hz => ?_)⟩
  rw [D.field_emb,D.field_emb,D.operatorAt_apply,(D.iso z).symm_apply_apply,← map_sub]
  refine (D.iso_norm z _).trans_lt ?_
  calc
    _ ≤ (D.actionBound+1)*‖T z (D.emb z c)-D.emb z d‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (D.actionBound+1)*δ := mul_lt_mul_of_pos_left hz (by positivity [D.actionBound_nonneg])
    _ = ε := by dsimp only [δ]; field_simp [show D.actionBound+1 ≠ 0 by linarith [D.actionBound_nonneg]]

def sectionOperator (T : I → E →L[ℂ] E) (hT : ∀ x, Continuous fun z => T z x)
    {M : ℝ} (hM : 0 ≤ M) (hTb : ∀ z, ‖T z‖ ≤ M) : D.field.sections →L[ℂ] D.field.sections :=
  D.field.fieldOp (fun z => D.operatorAt z (T z)) (D.actionBound*M) (mul_nonneg D.actionBound_nonneg hM)
    (fun z => (D.operatorAt_norm z (T z)).trans (mul_le_mul_of_nonneg_left (hTb z) D.actionBound_nonneg))
    (D.operatorAt_coreApprox T hT hM hTb)

end InterpolationSide
end Bost.Lafforgue
