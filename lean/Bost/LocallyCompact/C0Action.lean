module

public import Definitions.LocallyCompact.C0Action

public import Bost.Analytic.CutoffProjection
public import Bost.Analytic.C0OpenClosed
public import Bost.LocallyCompact.HaarConvolution
public import Mathlib.Topology.Algebra.ProperAction.Basic

@[expose] public section

noncomputable section
open scoped ZeroAtInfty Pointwise
open Filter Set Topology ZeroAtInftyContinuousMap

namespace Bost.LocallyCompact

variable {G X T 𝕜 A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

omit [T2Space X] in
theorem continuous_of_compact_support_family [TopologicalSpace T] (f : T → C₀(X, A))
    (hf : Continuous fun p : T × X => f p.1 p.2) {D : Set X} (hD : IsCompact D)
    (hzero : ∀ t x, x ∉ D → f t x = 0) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : ∀ᶠ s in 𝓝 t, ∀ x ∈ D, dist (f s x) (f t x) < ε / 2 := by
    apply hD.eventually_forall_of_forall_eventually
    intro x _
    apply ((hf.dist ((f t).continuous.comp continuous_snd)).continuousAt.eventually_lt
      (g := fun _ => ε / 2) continuousAt_const)
    change dist (f t x) (f t x) < ε / 2
    simpa only [dist_self] using half_pos he
  filter_upwards [hp] with s hs
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply (BoundedContinuousFunction.norm_le (half_pos he).le).mpr
  intro x
  change ‖f s x - f t x‖ ≤ ε / 2
  by_cases hx : x ∈ D
  · simpa only [dist_eq_norm] using (hs x hx).le
  · simp [hzero _ _ hx, (half_pos he).le]

omit [IsTopologicalGroup G] [T2Space X] in
theorem continuous_of_jointlyContinuous_translationNorm (F : G → C₀(X, A)) (f : C₀(X, A))
    (hF : Continuous (fun z : G × X => F z.1 z.2))
    (hnorm : ∀ g x, ‖F g x‖ = ‖f (g⁻¹ • x)‖) : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro g
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let D := {x : X | ε / 4 ≤ ‖f x‖}
    have hD : IsCompact D := Bost.Analytic.isCompact_c0_superlevel f (by positivity)
    obtain ⟨K,hK,hg⟩ := exists_compact_mem_nhds g
    let L := K • D
    have hL : IsCompact L := hK.smul_set hD
    have hcont : Continuous fun z : G × X => dist (F z.1 z.2) (F g z.2) :=
      hF.dist ((F g).continuous.comp continuous_snd)
    have hnear : ∀ᶠ h in 𝓝 g, ∀ x ∈ L, dist (F h x) (F g x) < ε / 2 := by
      apply hL.eventually_forall_of_forall_eventually
      intro x _
      apply hcont.continuousAt.eventually_lt continuousAt_const
      simpa only [dist_self] using half_pos he
    have hgK : g ∈ K := mem_of_mem_nhds hg
    filter_upwards [hnear,hg] with h hh hK'
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self he)
    apply (BoundedContinuousFunction.norm_le (half_pos he).le).mpr
    intro x
    change ‖F h x - F g x‖ ≤ ε / 2
    by_cases hx : x ∈ L
    · simpa only [dist_eq_norm] using (hh x hx).le
    · have hD' (u : G) (hu : u ∈ K) : ‖f (u⁻¹ • x)‖ < ε / 4 := by
        apply lt_of_not_ge
        intro hge
        apply hx
        exact ⟨u, hu, u⁻¹ • x, hge, smul_inv_smul u x⟩
      linarith [norm_sub_le (F h x) (F g x), (hnorm h x).symm ▸ hD' h hK', (hnorm g x).symm ▸ hD' g hgK]

end Bost.LocallyCompact
