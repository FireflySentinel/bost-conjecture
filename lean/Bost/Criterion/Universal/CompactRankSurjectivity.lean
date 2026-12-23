module

public import Bost.Criterion.Universal.CompactRankDensity

@[expose] public noncomputable section
open TopologicalSpace

namespace Bost.Criterion.Universal

open Analytic Statement KK

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action)
  (F : EquivariantHilbertModule.{u} Y.alg.action)
  (f : compact E →⋆ₙₐ[𝕜] compact F)


theorem compactHom_closedRange (hf : Isometry f) : IsClosed (Set.range f) :=
  hf.isClosedEmbedding.isClosed_range

theorem surjective_of_dense_compactRankOne (hf : Isometry f) {s : Set F.hilbert.V}
    (hs : Dense (Submodule.span 𝕜 s : Set F.hilbert.V))
    (hr : ∀ x ∈ s, ∀ y ∈ s, compactRankOne F x y ∈ Set.range f) : Function.Surjective f := by
  let W := LinearMap.range ({toFun := f, map_add' := map_add f, map_smul' := map_smul f} : compact E →ₗ[𝕜] compact F)
  have hw : IsClosed (W : Set (compact F)) := hf.isClosedEmbedding.isClosed_range
  intro a
  change a ∈ W
  apply closure_minimal _ hw (compactRankOne_dense F a)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact compactRankOne_mem_closed_of_dense F hs W hw hr x y

end Bost.Criterion.Universal
