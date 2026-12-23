module

public import Bost.Lafforgue.Poincare.EquivariantSmoothConv

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def volumeDensity (x : V) : ℝ := |LinearMap.det ((C.frame x : V →L[ℝ] V) : V →ₗ[ℝ] V)|

omit [MeasurableSpace V] [BorelSpace V] in
theorem volumeDensity_nonneg (x : V) : 0 ≤ C.volumeDensity x := abs_nonneg _

omit [MeasurableSpace V] [BorelSpace V] in
theorem small_frame_density (R : ℝ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x y : V,
    ‖x‖ ≤ R → Dist.dist x y < δ →
      ‖(C.frame y : V →L[ℝ] V).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ 2 ∧ C.volumeDensity x ≤ 2*C.volumeDensity y := by
  let K := Metric.closedBall (0:V) (R+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hc := hK.uniformContinuousOn_of_continuous C.sch_continuous_frame.continuousOn
  have hd := hK.uniformContinuousOn_of_continuous C.continuous_absDet.continuousOn
  obtain ⟨δ₁,hδ₁,h₁⟩ := Metric.uniformContinuousOn_iff.1 hc 1 one_pos
  obtain ⟨δ₂,hδ₂,h₂⟩ := Metric.uniformContinuousOn_iff.1 hd 1 one_pos
  let δ := min 1 (min δ₁ δ₂)
  refine ⟨δ,lt_min one_pos (lt_min hδ₁ hδ₂),min_le_left _ _, fun x y hx hxy => ?_⟩
  have hx' : x ∈ K := mem_closedBall_zero_iff.2 (by linarith)
  have hy' : y ∈ K := mem_closedBall_zero_iff.2 (by
    have h : ‖y‖-‖x‖ ≤ Dist.dist y x := by
      rw [dist_eq_norm]
      exact norm_sub_norm_le y x
    have hc' : Dist.dist y x = Dist.dist x y := _root_.dist_comm y x
    rw [hc'] at h
    have hlim := hxy.trans_le (min_le_left (1:ℝ) (min δ₁ δ₂))
    linarith)
  have hxy₁ := hxy.trans_le ((min_le_right (1:ℝ) (min δ₁ δ₂)).trans (min_le_left _ _))
  have hxy₂ := hxy.trans_le ((min_le_right (1:ℝ) (min δ₁ δ₂)).trans (min_le_right _ _))
  have hframe : ‖(C.frame y : V →L[ℝ] V) - (C.frame x : V →L[ℝ] V)‖ ≤ 1 := by
    have hd' : Dist.dist y x = Dist.dist x y := _root_.dist_comm y x
    have h := h₁ y hy' x hx' (by rwa [hd'])
    rw [dist_eq_norm] at h
    exact h.le
  have hident : (C.frame x : V →L[ℝ] V).comp ((C.frame x).symm : V →L[ℝ] V) = ContinuousLinearMap.id ℝ V := by ext v; simp
  have he : (C.frame y : V →L[ℝ] V).comp ((C.frame x).symm : V →L[ℝ] V) =
    ((C.frame y : V →L[ℝ] V)-(C.frame x : V →L[ℝ] V)).comp ((C.frame x).symm : V →L[ℝ] V) + ContinuousLinearMap.id ℝ V := by
    rw [ContinuousLinearMap.sub_comp,hident,sub_add_cancel]
  refine ⟨?_,?_⟩
  · rw [he]
    calc _ ≤ ‖((C.frame y : V →L[ℝ] V)-(C.frame x : V →L[ℝ] V)).comp ((C.frame x).symm : V →L[ℝ] V)‖ + ‖ContinuousLinearMap.id ℝ V‖ := norm_add_le _ _
      _ ≤ 1*1+1 := add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hframe (C.norm_frame_symm_le x) (norm_nonneg _) zero_le_one)) ContinuousLinearMap.norm_id_le
      _ = _ := by norm_num
  · have h := h₂ x hx' y hy' hxy₂
    change Dist.dist (C.volumeDensity x) (C.volumeDensity y) < 1 at h
    rw [Real.dist_eq,abs_lt] at h
    have hdy := C.frame_det_abs_ge_one y
    change 1 ≤ C.volumeDensity y at hdy
    linarith [h.2]

omit [MeasurableSpace V] [BorelSpace V] in
theorem unfrm_frame_compare (k : ℕ) (f : V → Lam V) (x y : V) :
    ‖(C.unfrm f k y).compContinuousLinearMap ((C.frame x).symm : V →L[ℝ] V)‖ₑ ≤
      ‖(C.unfrm f k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ *
      ‖(C.frame y : V →L[ℝ] V).comp ((C.frame x).symm : V →L[ℝ] V)‖ₑ^k := by
  have he : (C.unfrm f k y).compContinuousLinearMap ((C.frame x).symm : V →L[ℝ] V) =
      ((C.unfrm f k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)).compContinuousLinearMap
        ((C.frame y : V →L[ℝ] V).comp ((C.frame x).symm : V →L[ℝ] V)) := by
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    change (C.frame x).symm (v i) = (C.frame y).symm (C.frame y ((C.frame x).symm (v i)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [he]
  exact sch_enorm_compCLM_le _ _

omit [MeasurableSpace V] [BorelSpace V] in
theorem unfrm_frame_compare_bound : ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ (f : V → Lam V) (x y : V) (k : ℕ),
    k < Module.finrank ℝ V+1 → ‖(C.frame y : V →L[ℝ] V).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ 2 →
      ‖(C.unfrm f k y).compContinuousLinearMap ((C.frame x).symm : V →L[ℝ] V)‖ₑ ≤ A*‖f y‖ₑ := by
  obtain ⟨K,hK,hKb⟩ := C.sch_nrm_unfrm
  refine ⟨K*2^Module.finrank ℝ V,ENNReal.mul_ne_top hK (ENNReal.pow_ne_top (by norm_num)),fun f x y k hk hxy => ?_⟩
  have h1 := (C.sch_term_le_nrm (C.unfrm f) hk y).trans (hKb f y)
  have h2 : ‖(C.frame y : V →L[ℝ] V).comp ((C.frame x).symm : V →L[ℝ] V)‖ₑ^k ≤ 2^Module.finrank ℝ V := by
    have h : ‖(C.frame y : V →L[ℝ] V).comp ((C.frame x).symm : V →L[ℝ] V)‖ₑ ≤ 2 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hxy
    exact (pow_le_pow_left₀ zero_le h k).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  exact ((C.unfrm_frame_compare k f x y).trans (mul_le_mul' h1 h2)).trans_eq (by ring)

noncomputable def chartConvRaw (φ : ContDiffBump (0:V)) (f : V → Lam V) : V → Lam V :=
  C.frmT (smoothConv φ (C.unfrm f))

theorem chartConv_local_bound : ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ (R : ℝ), ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    (∀ x y : V, ‖x‖ ≤ R → Dist.dist x y < δ → C.volumeDensity x ≤ 2*C.volumeDensity y) ∧
    ∀ (φ : ContDiffBump (0:V)), φ.rOut ≤ δ → ∀ f : V → Lam V, ∀ x : V, ‖x‖ ≤ R →
      ‖C.chartConvRaw φ f x‖ₑ ≤ A*∫⁻ z, ENNReal.ofReal (φ.normed (volume : Measure V) z)*‖f (x-z)‖ₑ ∂volume := by
  obtain ⟨K,hK,hKb⟩ := C.sch_enorm_frmT
  obtain ⟨D,hD,hDb⟩ := C.unfrm_frame_compare_bound
  let N := (Module.finrank ℝ V+1 : ℝ≥0∞)
  refine ⟨K*N*D,ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (by simp [N])) hD,fun R => ?_⟩
  obtain ⟨δ,hδ,hδ1,hδb⟩ := C.small_frame_density R
  refine ⟨δ,hδ,hδ1,fun x y hx hxy => (hδb x y hx hxy).2,fun φ hφ f x hx => ?_⟩
  let H := ∫⁻ z, ENNReal.ofReal (φ.normed (volume : Measure V) z)*‖f (x-z)‖ₑ ∂volume
  have hcomp (k : ℕ) (hk : k ∈ Finset.range (Module.finrank ℝ V+1)) :
      ‖((smoothConv φ (C.unfrm f)) k x).compContinuousLinearMap ((C.frame x).symm : V →L[ℝ] V)‖ₑ ≤ D*H := by
    let F := ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin k) (F := ℂ) ((C.frame x).symm : V →L[ℝ] V)
    rw [smoothConv_apply]
    refine (sch_enorm_clm_integral_le _ F _).trans ?_
    rw [← lintegral_const_mul' _ _ hD]
    refine lintegral_mono fun z => ?_
    rw [map_smul,enorm_smul,Real.enorm_eq_ofReal (φ.nonneg_normed z)]
    by_cases hzero : φ.normed (volume : Measure V) z = 0
    · rw [hzero,ENNReal.ofReal_zero,zero_mul,zero_mul,mul_zero]
    · have hz : z ∈ Metric.ball (0 : V) φ.rOut := by
        rw [← φ.support_normed_eq (μ := (volume : Measure V))]; exact hzero
      have hxy : Dist.dist x (x-z) < δ := by
        have hzn := mem_ball_zero_iff.1 hz
        simpa [dist_eq_norm,sub_sub_cancel] using hzn.trans_le hφ
      have hb := hDb f x (x-z) k (Finset.mem_range.1 hk) (hδb x (x-z) hx hxy).1
      exact (mul_le_mul_right hb _).trans_eq (by ring)
  calc _ ≤ K * C.schNrm (smoothConv φ (C.unfrm f)) x := hKb _ _
    _ ≤ K * ∑ _k ∈ Finset.range (Module.finrank ℝ V+1), D*H := mul_le_mul_right (Finset.sum_le_sum hcomp) _
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; dsimp [N,H]; push_cast; ring

end Chart

end Bost.Lafforgue
