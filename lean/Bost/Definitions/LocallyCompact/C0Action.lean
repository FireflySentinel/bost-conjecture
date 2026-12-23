module

public import Definitions.Analytic.CutoffProjection
public import Definitions.LocallyCompact.StronglyContinuous

@[expose] public section

noncomputable section

open scoped ZeroAtInfty Pointwise

open Filter Set Topology ZeroAtInftyContinuousMap

namespace Bost.LocallyCompact

variable {G X 𝕜 A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

instance : (Bost.Analytic.zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := X) (A := A)).StronglyContinuous where
  continuous_orbit f := by
    let F : G → C₀(X, A) := fun g => Bost.Analytic.translateZeroAtInfty g f
    change Continuous F
    have hF : Continuous (fun z : G × X => F z.1 z.2) :=
      f.continuous.comp (continuous_fst.inv.smul continuous_snd)
    have hnorm (g : G) (x : X) : ‖F g x‖ = ‖f (g⁻¹ • x)‖ := rfl
    apply continuous_iff_continuousAt.mpr
    intro g
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let D := {x : X | ε / 4 ≤ ‖f x‖}
    have hD : IsCompact D := by
      have h : {x : X | ‖f x‖ < (ε / 4)} ∈ cocompact X := by
        change ∀ᶠ x in cocompact X, ‖f x‖ < (ε / 4)
        simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp (zero_at_infty f) (ε / 4) (by positivity))
      obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp h
      refine hK.of_isClosed_subset (isClosed_le continuous_const f.continuous.norm) ?_
      intro x hx
      by_contra hxK
      exact (not_lt.mpr (show (ε / 4) ≤ ‖f x‖ from hx)) (show ‖f x‖ < (ε / 4) from hsub hxK)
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
