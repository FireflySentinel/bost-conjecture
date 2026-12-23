module

public import Bost.Almost.ScalarHilbertFredholm

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem compact_finiteRangeApprox (T : E →L[ℂ] E) (hT : IsCompactOperator T) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : E →L[ℂ] E, ‖T-A‖ < ε ∧ ∃ W : Submodule ℂ E,
      FiniteDimensional ℂ W ∧ ∀ x, A x ∈ W := by
  obtain ⟨K,hK,hTK⟩ := hT.image_closedBall_subset_compact 1
  obtain ⟨s,hs,hsK⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε/2) (by positivity)
  let W := Submodule.span ℂ s
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ hs
  let P := W.starProjection
  let A := P*T
  have hn : ‖T-A‖ ≤ ε/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hTx : T x ∈ K := hTK ⟨x,by simp [Metric.mem_closedBall,dist_eq_norm,hx],rfl⟩
    have hsx := hsK hTx
    simp only [Set.mem_iUnion] at hsx
    obtain ⟨y,hy,hyx⟩ := hsx
    have hv : y ∈ W := Submodule.subset_span hy
    change ‖T x-P (T x)‖ ≤ ε/2
    rw [← dist_eq_norm,W.dist_starProjection_eq_infDist]
    exact (Metric.infDist_le_dist_of_mem hv).trans (Metric.mem_ball.mp hyx).le
  exact ⟨A,hn.trans_lt (half_lt_self hε),W,inferInstance,fun x => W.starProjection_apply_mem (T x)⟩

end Bost.Lafforgue.Dirac
