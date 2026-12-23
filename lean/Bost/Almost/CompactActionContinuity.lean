module

public import Bost.Almost.GraphInterpolationCompact
public import Bost.Almost.GraphNormalizedCompact

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Z : Type*} [TopologicalSpace Z]
    (A B : Z → E →L[ℂ] E) (hA : Continuous A) (hAK : ∀ z, IsCompactOperator (A z))
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ z, ‖B z‖ ≤ C)
    (hBS : ∀ x : E, Continuous fun z => star (B z) x)

include hA hAK hB hBS in
theorem compactFamily_mul_strongStar_continuous : Continuous fun z => A z*B z := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hnorm (w : Z) : ‖star (B w)-star (B z)‖ ≤ 2*C := (norm_sub_le _ _).trans (by
    rw [norm_star,norm_star,two_mul]
    exact add_le_add (hB w) (hB z))
  have hstrong (x : E) : Tendsto (fun w => (star (B w)-star (B z)) x) (𝓝 z) (𝓝 0) := by
    simpa only [_root_.sub_apply,sub_self] using ((hBS x).tendsto z).sub_const (star (B z) x)
  have h := compact_strong_left (star (A z)) (compact_adjoint_of_compact (hAK z))
    (fun w => star (B w)-star (B z)) (.of_forall hnorm) hstrong
  change Tendsto (fun w => (star (B w)-star (B z))*star (A z)) (𝓝 z) (𝓝 0) at h
  have hr : Tendsto (fun w => A z*(B w-B z)) (𝓝 z) (𝓝 0) := by
    have hh := h.star
    simpa only [star_mul,star_sub,star_star,star_zero] using hh
  have hn := ((hA.tendsto z).sub_const (A z)).norm
  rw [sub_self,norm_zero] at hn
  have hsmall := hn.const_mul C
  rw [mul_zero] at hsmall
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hsmall.eventually_lt_const (half_pos hε),Metric.tendsto_nhds.mp hr (ε/2) (half_pos hε)] with w hw₁ hw₂
  rw [dist_eq_norm,sub_zero] at hw₂
  rw [dist_eq_norm]
  have he : A w*B w-A z*B z=(A w-A z)*B w+A z*(B w-B z) := by noncomm_ring
  rw [he]
  have h₁ := (norm_mul_le (A w-A z) (B w)).trans (mul_le_mul_of_nonneg_left (hB w) (norm_nonneg _))
  refine (norm_add_le _ _).trans_lt ?_
  rw [mul_comm] at h₁
  linarith

end Bost.Lafforgue.Dirac
