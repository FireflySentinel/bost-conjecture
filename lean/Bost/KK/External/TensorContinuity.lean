module

public import Mathlib

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Bost.KK.External

theorem continuous_of_dense_isometric {G W : Type*} [TopologicalSpace G] [NormedAddCommGroup W]
    (U : G → W → W) (hi : ∀ g, Isometry (U g)) {s : Set W} (hs : Dense s)
    (hc : ∀ x ∈ s, Continuous fun g => U g x) (v : W) : Continuous fun g => U g v := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hx, hxv⟩ := hs.exists_dist_lt v (by positivity : 0 < ε / 3)
  have h := Metric.tendsto_nhds.mp ((hc x hx).continuousAt (x := g₀)) (ε / 3) (by positivity)
  filter_upwards [h] with g hg
  calc dist (U g v) (U g₀ v) ≤ dist (U g v) (U g x) + dist (U g x) (U g₀ x) + dist (U g₀ x) (U g₀ v) :=
        dist_triangle4 _ _ _ _
    _ = dist v x + dist (U g x) (U g₀ x) + dist x v := by rw [(hi g).dist_eq, (hi g₀).dist_eq]
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_comm x v]
        gcongr
    _ = ε := by ring

theorem continuous_of_dense_linear_span {L V : Type*} [TopologicalSpace L]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (U : L → V →L[ℂ] V)
    (hi : ∀ g, Isometry (U g)) {s : Set V}
    (hs : Dense (Submodule.span ℂ s : Set V))
    (hc : ∀ x ∈ s, Continuous fun g => U g x) (v : V) : Continuous fun g => U g v := by
  apply continuous_of_dense_isometric (fun g => U g) hi hs _ v
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact hc y hy
  | zero => simpa only [map_zero] using (continuous_const : Continuous fun _ : L => (0 : V))
  | add y z _ _ hy hz =>
    exact (hy.add hz).congr (fun g => (map_add (U g) y z).symm)
  | smul r y _ hy =>
    exact (hy.const_smul r).congr (fun g => (map_smul (U g) r y).symm)

end Bost.KK.External

namespace Bost.Analytic.ContinuousKasparovCycle

theorem continuous_of_dense_bounded {L₀ V₀ W₀ : Type*} [TopologicalSpace L₀]
    [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [NormedAddCommGroup W₀] [NormedSpace ℂ W₀]
    (U : L₀ → V₀ →L[ℂ] W₀) (K : ℝ) (hK : 0 ≤ K) (hU : ∀ g, ‖U g‖ ≤ K)
    {S : Set V₀} (hS : Dense S) (hC : ∀ x ∈ S, Continuous fun g => U g x) (x : V₀) :
    Continuous fun g => U g x := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let r := ε / (3 * (K+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hKr : K * r < ε / 3 := by
    dsimp [r]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 3*(K+1))]
    nlinarith
  obtain ⟨y,hy,hxy⟩ := hS.exists_dist_lt x hr
  have hxy' : dist y x < r := by rw [dist_comm]; exact hxy
  have hh := Metric.tendsto_nhds.mp ((hC y hy).continuousAt (x := g₀)) (ε/3) (by positivity)
  filter_upwards [hh] with g hg
  have hbound (g : L₀) (u v : V₀) : dist (U g u) (U g v) ≤ K * dist u v := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((U g).le_opNorm (u-v)).trans (mul_le_mul_of_nonneg_right (hU g) (norm_nonneg _))
  calc dist (U g x) (U g₀ x) ≤ dist (U g x) (U g y) + dist (U g y) (U g₀ y) + dist (U g₀ y) (U g₀ x) :=
        dist_triangle4 _ _ _ _
    _ ≤ K * dist x y + dist (U g y) (U g₀ y) + K * dist y x := by gcongr <;> apply hbound
    _ < ε := by
      have hx₁ := (mul_le_mul_of_nonneg_left hxy.le hK).trans_lt hKr
      have hx₂ := (mul_le_mul_of_nonneg_left hxy'.le hK).trans_lt hKr
      linarith

theorem continuous_of_dense_bounded_span {L₀ V₀ W₀ : Type*} [TopologicalSpace L₀]
    [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [NormedAddCommGroup W₀] [NormedSpace ℂ W₀]
    (U : L₀ → V₀ →L[ℂ] W₀) (K : ℝ) (hK : 0 ≤ K) (hU : ∀ g, ‖U g‖ ≤ K)
    {S : Set V₀} (hS : Dense (Submodule.span ℂ S : Set V₀))
    (hC : ∀ x ∈ S, Continuous fun g => U g x) (x : V₀) : Continuous fun g => U g x := by
  apply continuous_of_dense_bounded U K hK hU hS _ x
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact hC y hy
  | zero => simpa only [map_zero] using (continuous_const : Continuous fun _ : L₀ => (0 : W₀))
  | add y z _ _ hy hz => exact (hy.add hz).congr (fun g => (map_add (U g) y z).symm)
  | smul r y _ hy => exact (hy.const_smul r).congr (fun g => (map_smul (U g) r y).symm)

end Bost.Analytic.ContinuousKasparovCycle
