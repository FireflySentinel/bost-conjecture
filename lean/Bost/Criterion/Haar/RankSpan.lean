module

public import Bost.LocallyCompact.CompactMultiplierContinuity

@[expose] public noncomputable section
open ContinuousLinearMap
open scoped Classical

namespace Bost.Criterion.Haar

open Analytic

universe u v w

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] (M : HilbertModule 𝕜 B)

theorem compact_of_rankOne_dense {s : Set M.V} (hs : Dense (Submodule.span 𝕜 s : Set M.V))
    (W : Submodule 𝕜 (M.V →L[𝕜] M.V)) (hw : IsClosed (W : Set (M.V →L[𝕜] M.V)))
    (hr : ∀ x ∈ s, ∀ y ∈ s, M.rankOne x y ∈ W) : M.compactOperators ≤ W := by
  have h₁ (x : M.V) (hx : x ∈ s) (y : M.V) : M.rankOne x y ∈ W := by
    let L : M.V →ₛₗ[starRingEnd 𝕜] (M.V →L[𝕜] M.V) :=
      { toFun := M.rankOne x
        map_add' y z := ContinuousLinearMap.ext fun a => by
          rw [M.rankOne_apply, add_apply, M.rankOne_apply, M.rankOne_apply, M.inner_add_left,
            map_add,add_apply]
        map_smul' r y := ContinuousLinearMap.ext fun a => by
          rw [M.rankOne_apply, smul_apply, M.rankOne_apply, M.inner_smul_left, map_smul, smul_apply]
          rfl }
    have h : Submodule.span 𝕜 s ≤ W.comap L :=
      Submodule.span_le.mpr (fun z hz => hr x hx z hz)
    exact closure_minimal (fun z hz => h hz) (hw.preimage (M.continuous_rankOne_right x)) (hs y)
  have h₂ (x y : M.V) : M.rankOne x y ∈ W := by
    let L : M.V →ₗ[𝕜] (M.V →L[𝕜] M.V) :=
      { toFun := fun z => M.rankOne z y
        map_add' u v := ContinuousLinearMap.ext fun a => by
          rw [M.rankOne_apply,add_apply,M.rankOne_apply,M.rankOne_apply,map_add]
        map_smul' r u := ContinuousLinearMap.ext fun a => by
          rw [M.rankOne_apply, smul_apply, M.rankOne_apply, map_smul, RingHom.id_apply] }
    have h : Submodule.span 𝕜 s ≤ W.comap L :=
      Submodule.span_le.mpr (fun z hz => h₁ z hz y)
    exact closure_minimal (fun z hz => h hz) (hw.preimage (M.continuous_rankOne_left y)) (hs x)
  have h : Submodule.span 𝕜 (Set.range fun p : M.V × M.V => M.rankOne p.1 p.2) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨⟨x,y⟩,rfl⟩; exact h₂ x y)
  exact fun _ ha => closure_minimal (fun z hz => h hz) hw ha

end Bost.Criterion.Haar
