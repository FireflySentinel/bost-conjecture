module

public import Bost.Lafforgue.Poincare.EquivariantNearKernel
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

section IntegralKernel

variable {X Z E F : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable (K : X × Z → E →L[ℂ] F) (hK : Continuous K) (μ : Measure Z)

include hK

omit [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [CompleteSpace F] in
theorem kernel_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x z, ‖K (x,z)‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set (X × Z))).exists_bound_of_continuousOn hK.continuousOn
  exact ⟨|M|,abs_nonneg _,fun x z => (hM (x,z) (mem_univ _)).trans (le_abs_self _)⟩

omit [CompleteSpace F] in
theorem kernel_integrable (f : Z →₁[μ] E) (x : X) : Integrable (fun z => K (x,z) (f z)) μ := by
  obtain ⟨M,hM,hb⟩ := kernel_bound K hK
  have hf := memLp_one_iff_integrable.1 (Lp.memLp f)
  have hm : AEStronglyMeasurable (fun z => K (x,z)) μ := (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have he : AEStronglyMeasurable (fun z => K (x,z) (f z)) μ :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (F := F)).continuous.comp_aestronglyMeasurable (hm.prodMk hf.aestronglyMeasurable)
  exact (hf.norm.const_mul M).mono' he (.of_forall fun z => (K (x,z)).le_opNorm (f z) |>.trans (mul_le_mul_of_nonneg_right (hb x z) (norm_nonneg _)))

omit [CompleteSpace F] in
theorem kernel_norm_integral (M : ℝ) (hM : ∀ x z, ‖K (x,z)‖ ≤ M) (f : Z →₁[μ] E) (x : X) :
    ‖∫ z, K (x,z) (f z) ∂μ‖ ≤ M*‖f‖ := by
  have hf := memLp_one_iff_integrable.1 (Lp.memLp f)
  calc _ ≤ ∫ z, ‖K (x,z) (f z)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, M*‖f z‖ ∂μ := integral_mono_ae (kernel_integrable K hK μ f x).norm (hf.norm.const_mul M)
      (.of_forall fun z => (K (x,z)).le_opNorm (f z) |>.trans (mul_le_mul_of_nonneg_right (hM x z) (norm_nonneg _)))
    _ = _ := by rw [integral_const_mul,← L1.norm_eq_integral_norm]

omit [CompactSpace X] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [CompleteSpace F] in
theorem kernel_uniform_continuity_at (x₀ : X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ z : Z, ‖K (x,z)-K (x₀,z)‖ < ε := by
  have hC : Continuous (fun q : X × Z => ‖K q-K (x₀,q.2)‖) := (hK.sub (hK.comp (continuous_const.prodMk continuous_snd))).norm
  have h := (isCompact_univ : IsCompact (Set.univ : Set Z)).eventually_forall_of_forall_eventually
    (P := fun x z => ‖K (x,z)-K (x₀,z)‖ < ε) (fun z _ => by
      have ht := hC.tendsto (x₀,z)
      simp only [sub_self,norm_zero] at ht
      exact ht.eventually_lt_const hε)
  filter_upwards [h] with x hx
  exact fun z => hx z (mem_univ _)

omit [CompleteSpace F] in
theorem kernel_norm_difference (x x' : X) (M : ℝ) (hM : ∀ z, ‖K (x,z)-K (x',z)‖ ≤ M) (f : Z →₁[μ] E) :
    ‖(∫ z, K (x,z) (f z) ∂μ)-(∫ z, K (x',z) (f z) ∂μ)‖ ≤ M*‖f‖ := by
  have hf := memLp_one_iff_integrable.1 (Lp.memLp f)
  have hFi := (kernel_integrable K hK μ f x).sub (kernel_integrable K hK μ f x')
  rw [← integral_sub (kernel_integrable K hK μ f x) (kernel_integrable K hK μ f x')]
  calc _ ≤ ∫ z, ‖K (x,z) (f z)-K (x',z) (f z)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, M*‖f z‖ ∂μ := integral_mono_ae hFi.norm (hf.norm.const_mul M) (.of_forall fun z => by
      change ‖K (x,z) (f z)-K (x',z) (f z)‖ ≤ M*‖f z‖
      rw [← sub_apply]
      exact (K (x,z)-K (x',z)).le_opNorm (f z) |>.trans (mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)))
    _ = _ := by rw [integral_const_mul,← L1.norm_eq_integral_norm]

omit [CompleteSpace F] in
theorem kernel_value_continuous (f : Z →₁[μ] E) : Continuous fun x => ∫ z, K (x,z) (f z) ∂μ := by
  rw [continuous_iff_continuousAt]
  intro x₀
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let δ := ε/(‖f‖+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [kernel_uniform_continuity_at K hK x₀ δ hδ] with x hx
  rw [dist_eq_norm]
  refine (kernel_norm_difference K hK μ x x₀ δ (fun z => (hx z).le) f).trans_lt ?_
  dsimp [δ]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

noncomputable def kernelValue (f : Z →₁[μ] E) : X →ᵇ F :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => ∫ z, K (x,z) (f z) ∂μ, kernel_value_continuous K hK μ f⟩

omit [CompleteSpace F] in
theorem kernelValue_apply (f : Z →₁[μ] E) (x : X) : kernelValue K hK μ f x = ∫ z, K (x,z) (f z) ∂μ := rfl

noncomputable def kernelLin : (Z →₁[μ] E) →ₗ[ℂ] (X →ᵇ F) where
  toFun := kernelValue K hK μ
  map_add' f g := by
    apply BoundedContinuousFunction.ext
    intro x
    simp only [kernelValue_apply,BoundedContinuousFunction.add_apply]
    rw [← integral_add (kernel_integrable K hK μ f x) (kernel_integrable K hK μ g x)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with z hz
    change K (x,z) ((f+g : Z →₁[μ] E) z) = K (x,z) (f z)+K (x,z) (g z)
    rw [hz,Pi.add_apply,map_add]
  map_smul' c f := by
    apply BoundedContinuousFunction.ext
    intro x
    simp only [kernelValue_apply,BoundedContinuousFunction.smul_apply,RingHom.id_apply]
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with z hz
    change K (x,z) ((c • f : Z →₁[μ] E) z) = c • K (x,z) (f z)
    rw [hz,Pi.smul_apply,map_smul]

noncomputable def kernelOp : (Z →₁[μ] E) →L[ℂ] (X →ᵇ F) :=
  (kernelLin K hK μ).mkContinuousOfExistsBound (by
    obtain ⟨M,hM,hb⟩ := kernel_bound K hK
    refine ⟨M,fun f => (BoundedContinuousFunction.norm_le (mul_nonneg hM (norm_nonneg _))).2 fun x => ?_⟩
    exact kernel_norm_integral K hK μ M hb f x)

omit [CompleteSpace F] in
theorem kernelOp_apply (f : Z →₁[μ] E) (x : X) : kernelOp K hK μ f x = ∫ z, K (x,z) (f z) ∂μ := rfl

omit [CompleteSpace F] in
theorem kernelOp_compact [FiniteDimensional ℂ F] : IsCompactOperator (kernelOp K hK μ) := by
  let : ProperSpace F := FiniteDimensional.proper ℂ F
  obtain ⟨M,hM,hb⟩ := kernel_bound K hK
  let A := kernelOp K hK μ '' Metric.closedBall (0 : Z →₁[μ] E) 1
  have hA : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : F) M) (isCompact_closedBall _ _) A ?_ ?_
    · rintro f x ⟨u,hu,rfl⟩
      rw [mem_closedBall_zero_iff,kernelOp_apply]
      exact (kernel_norm_integral K hK μ M hb u x).trans (mul_le_of_le_one_right hM (mem_closedBall_zero_iff.1 hu))
    · intro x₀
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      filter_upwards [kernel_uniform_continuity_at K hK x₀ (ε/2) (half_pos hε)] with x hx f
      obtain ⟨_,⟨u,hu,rfl⟩⟩ := f
      rw [dist_eq_norm,norm_sub_rev]
      change ‖(∫ z, K (x,z) (u z) ∂μ)-(∫ z, K (x₀,z) (u z) ∂μ)‖ < ε
      exact (kernel_norm_difference K hK μ x x₀ (ε/2) (fun z => (hx z).le) u).trans_lt
        ((mul_le_of_le_one_right (half_pos hε).le (mem_closedBall_zero_iff.1 hu)).trans_lt (half_lt_self hε))
  refine ⟨closure A,hA,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : Z →₁[μ] E) one_pos] with f hf
  exact subset_closure ⟨f,hf,rfl⟩

end IntegralKernel

end Bost.Lafforgue
