module

public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

@[expose] public section

noncomputable section
open Filter Set Topology
open scoped CStarAlgebra

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [StarRing B] [CStarRing B] (M : HilbertModule 𝕜 B)

theorem tendsto_right_of_approximateUnit {J : Type*} (l : Filter J) (e : J → B)
    (he : ∀ᶠ j in l, star (e j) = e j ∧ ‖e j‖ ≤ 1) (x : M.V)
    (h : Tendsto (fun j => M.inner x x * e j) l (𝓝 (M.inner x x))) :
    Tendsto (fun j => M.right (e j) x) l (𝓝 x) := by
  let a := M.inner x x
  let b (j : J) := a - a * e j
  have hb : Tendsto b l (𝓝 0) := by
    change Tendsto (fun j => a * e j) l (𝓝 a) at h
    simpa only [b,sub_self] using (tendsto_const_nhds (x := a)).sub h
  have hc : Tendsto (fun j => e j * b j) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he,Metric.tendsto_nhds.mp hb ε hε] with j hu hj
    rw [dist_zero_right] at hj ⊢
    calc
      _ ≤ ‖e j‖ * ‖b j‖ := norm_mul_le _ _
      _ ≤ 1 * ‖b j‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ < ε := by simpa only [one_mul] using hj
  have hinner : Tendsto (fun j =>
      M.inner (x - M.right (e j) x) (x - M.right (e j) x)) l (𝓝 0) := by
    have ht : Tendsto (fun j => b j - e j * b j) l (𝓝 0) := by
      simpa only [sub_zero] using hb.sub hc
    apply ht.congr'
    filter_upwards [he] with j hu
    have hleft : M.inner (x - M.right (e j) x) x = a - e j * a := by
      rw [← M.inner_star x, M.inner_sub_right, M.inner_right, star_sub, star_mul,
        M.inner_star, hu.1]
    rw [M.inner_sub_right, M.inner_right, hleft]
    dsimp only [b]
    noncomm_ring
  have hn : Tendsto (fun j => Real.sqrt ‖M.inner (x - M.right (e j) x) (x - M.right (e j) x)‖)
      l (𝓝 0) := by
    simpa only [norm_zero,Real.sqrt_zero,Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hinner.norm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hn ε hε] with j hj
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    M.inner_norm,Real.sqrt_sq (norm_nonneg _)] at hj
  rw [dist_comm,dist_eq_norm]
  exact hj

section Complex

variable {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (N : HilbertModule ℂ D)

theorem mem_closure_right_range (x : N.V) : x ∈ closure (range (fun d : D => N.right d x)) := by
  let l := CStarAlgebra.approximateUnit D
  have h := CStarAlgebra.increasingApproximateUnit D
  let _ : NeBot l := h.neBot
  have he : ∀ᶠ d : D in l, star d = d ∧ ‖d‖ ≤ 1 :=
    (h.eventually_nonneg.and h.eventually_norm).mono fun d hd => ⟨hd.1.isSelfAdjoint.star_eq,hd.2⟩
  exact mem_closure_of_tendsto (N.tendsto_right_of_approximateUnit l id he x
    (h.tendsto_mul_left (N.inner x x))) (Eventually.of_forall mem_range_self)

end Complex

end Bost.Analytic.HilbertModule
