module

public import Definitions.CrossedProduct.Basic

@[expose] public section

noncomputable section
open Filter Topology

namespace Bost.Asymptotic

variable {G J D : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing J] [NormedSpace ℂ J] [StarRing J]
  [NonUnitalNormedRing D] [NormedSpace ℂ D] [StarRing D]

structure QuasicentralUnit (α : IsometricAction ℂ G J) (ι : J →⋆ₙₐ[ℂ] D) (S : Set D) where
  unit : Set.Ici (1 : ℝ) → J
  continuous_unit : Continuous unit
  positive (t : Set.Ici (1 : ℝ)) : ∃ b : J, unit t = star b * b
  norm_le_one (t : Set.Ici (1 : ℝ)) : ‖unit t‖ ≤ 1
  approximate (x : J) : Tendsto (fun t => unit t * x - x) atTop (𝓝 0)
  central (x : D) : x ∈ S → Tendsto (fun t => ι (unit t) * x - x * ι (unit t)) atTop (𝓝 0)
  invariant (K : Set G) : IsCompact K →
    TendstoUniformlyOn (fun (t : Set.Ici (1 : ℝ)) (g : G) => α g (unit t) - unit t) (fun _ => 0) atTop K

def QuasicentralUnit.restrict {α : IsometricAction ℂ G J} {ι : J →⋆ₙₐ[ℂ] D} {S S' : Set D}
    (u : QuasicentralUnit α ι S') (h : S ⊆ S') : QuasicentralUnit α ι S :=
  { u with central := fun x hx => u.central x (h hx) }

end Bost.Asymptotic
