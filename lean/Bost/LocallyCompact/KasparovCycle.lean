module

public import Definitions.LocallyCompact.KasparovCycle

public import Bost.Analytic.CycleDescent
public import Bost.LocallyCompact.HaarConvolution

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace Bost.Analytic

variable {G V : Type*} [TopologicalSpace G] [NormedAddCommGroup V]

theorem continuous_uncurry_isometric (U : G → V → V)
    (hi : ∀ g, Isometry (U g)) (hc : ∀ x, Continuous fun g => U g x) :
    Continuous fun z : G × V => U z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hx : ∀ᶠ z : G × V in 𝓝 x, dist z.2 x.2 < ε / 2 :=
    Metric.continuousAt_iff'.mp continuous_snd.continuousAt _ (half_pos hε)
  have hg : ∀ᶠ z : G × V in 𝓝 x, dist (U z.1 x.2) (U x.1 x.2) < ε / 2 :=
    Metric.continuousAt_iff'.mp ((hc x.2).comp continuous_fst).continuousAt _ (half_pos hε)
  filter_upwards [hx, hg] with z hz hw
  calc
    dist (U z.1 z.2) (U x.1 x.2) ≤ dist (U z.1 z.2) (U z.1 x.2) + dist (U z.1 x.2) (U x.1 x.2) :=
      dist_triangle _ _ _
    _ < ε := by rw [(hi z.1).dist_eq]; linarith

variable {𝕜 A B : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

namespace EquivariantHilbertModule

variable (E : EquivariantHilbertModule β)

omit [StarModule 𝕜 B] in
theorem continuous_act [E.StronglyContinuous] : Continuous fun z : G × E.hilbert.V => E.act z.1 z.2 :=
  continuous_uncurry_isometric (fun g x => E.act g x) (fun g => (E.act g).isometry)
    (StronglyContinuous.continuous_orbit (E := E))

omit [StarModule 𝕜 B] in
theorem continuous_translate_apply [IsTopologicalGroup G] [E.StronglyContinuous]
    (T : E.hilbert.V →L[𝕜] E.hilbert.V) (x : E.hilbert.V) :
    Continuous fun g : G => E.translateMap g T x := by
  simp only [E.translateMap_apply]
  have h := (StronglyContinuous.continuous_orbit (E := E) x).comp (continuous_inv : Continuous (Inv.inv : G → G))
  exact E.continuous_act.comp (continuous_id.prodMk (T.continuous.comp h))

end EquivariantHilbertModule

namespace CovariantRepresentation

variable [NormedSpace 𝕜 V] (P : CovariantRepresentation α V)

class StronglyContinuous : Prop where
  continuous_orbit (x : V) : Continuous fun g : G => P.group g x

omit [StarRing A] [CStarRing A] [TopologicalSpace G] in
theorem group_isometry (g : G) : Isometry (P.group g) := by
  apply AddMonoidHomClass.isometry_of_norm _
  intro x
  have hle (g : G) (x : V) : ‖P.group g x‖ ≤ ‖x‖ := ((P.group g).le_opNorm x).trans
    ((mul_le_mul_of_nonneg_right (P.group_bound g) (norm_nonneg x)).trans_eq (one_mul _))
  refine le_antisymm (hle g x) ?_
  have h := hle g⁻¹ (P.group g x)
  change ‖(P.group g⁻¹ * P.group g) x‖ ≤ _ at h
  rw [← map_mul, inv_mul_cancel, map_one] at h
  exact h

omit [StarRing A] [CStarRing A] in
theorem continuous_group [P.StronglyContinuous] : Continuous fun z : G × V => P.group z.1 z.2 :=
  continuous_uncurry_isometric (fun g x => P.group g x) P.group_isometry
    (StronglyContinuous.continuous_orbit (P := P))

end CovariantRepresentation

namespace ContinuousKasparovCycle

def ofDiscrete [DiscreteTopology G] (c : KasparovCycle α β) : ContinuousKasparovCycle α β where
  toKasparovCycle := c
  continuous_domain := ⟨fun _ => continuous_of_discreteTopology⟩
  continuous_codomain := ⟨fun _ => continuous_of_discreteTopology⟩
  continuous_module := ⟨fun _ => continuous_of_discreteTopology⟩
  continuous_equivariance_defect _ := continuous_of_discreteTopology

instance (c : ContinuousKasparovCycle α β) : c.toKasparovCycle.covariantRepresentation.StronglyContinuous :=
  ⟨c.continuous_module.continuous_orbit⟩

end ContinuousKasparovCycle
end Bost.Analytic
