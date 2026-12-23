module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.CompactOpen

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason

universe u

structure Chart (G : Type u) [Group G] [TopologicalSpace G] (d : ℕ) where
  Φ : EuclideanSpace ℝ (Fin d) → C(ℝ, G)
  map_add : ∀ v s t, Φ v (s + t) = Φ v s * Φ v t
  existsUnique : ∀ γ : C(ℝ, G), (∀ s t, γ (s + t) = γ s * γ t) → ∃! v, Φ v = γ
  map_smul : ∀ (c : ℝ) v t, Φ (c • v) t = Φ v (c * t)
  tendsto_add : ∀ v w, ∀ᶠ t in 𝓝 (0 : ℝ),
    Tendsto (fun n : ℕ => (Φ v (t / n) * Φ w (t / n)) ^ n) atTop (𝓝 (Φ (v + w) t))
  isEmbedding : Topology.IsEmbedding Φ
  mem_nhds : ∀ U : Subgroup G, IsClosed (U : Set G) → ∀ V ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
    (fun v => Φ v 1) '' (V ∩ {v | ∀ t, Φ v t ∈ U}) ∈ 𝓝[(U : Set G)] 1

end Bost.LieQuotient.Gleason
