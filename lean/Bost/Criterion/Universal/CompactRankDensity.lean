module

public import Bost.Criterion.Universal.CompactNondegenerate

@[expose] public noncomputable section
open ContinuousLinearMap TopologicalSpace
open scoped Classical

namespace Bost.Criterion.Universal

open Analytic Statement KK


section Generic
variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] (M : HilbertModule 𝕜 B)

local notation "R" => M.adjointableRankOne

theorem adjRankOne_add_left (x y z : M.V) : R (x+y) z = R x z + R y z := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro w
  change M.right (M.inner z w) (x+y) = M.right (M.inner z w) x + M.right (M.inner z w) y
  exact map_add _ _ _

theorem adjRankOne_add_right (x y z : M.V) : R x (y+z) = R x y + R x z := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro w
  change M.right (M.inner (y+z) w) x = M.right (M.inner y w) x + M.right (M.inner z w) x
  rw [M.inner_add_left,map_add,add_apply]

theorem adjRankOne_smul_left (r : 𝕜) (x y : M.V) : R (r • x) y = r • R x y := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro w
  change M.right (M.inner y w) (r • x) = r • M.right (M.inner y w) x
  exact map_smul _ _ _

theorem adjRankOne_smul_right (r : 𝕜) (x y : M.V) : R x (r • y) = star r • R x y := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro w
  change M.right (M.inner (r • y) w) x = star r • M.right (M.inner y w) x
  rw [M.inner_smul_left,map_smul,smul_apply]

theorem adjRankOne_zero_left (y : M.V) : R 0 y = 0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro w
  change M.right (M.inner y w) 0 = 0
  exact map_zero _

theorem adjRankOne_zero_right (x : M.V) : R x 0 = 0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro w
  change M.right (M.inner 0 w) x = 0
  rw [M.inner_zero_left,map_zero,zero_apply]

theorem continuous_adjRankOne_left (y : M.V) : Continuous fun x => R x y :=
  (M.continuous_rankOne_left y).subtype_mk _

theorem continuous_adjRankOne_right (x : M.V) : Continuous fun y => R x y :=
  (M.continuous_rankOne_right x).subtype_mk _

theorem adjRankOne_mem_closed_of_dense {s : Set M.V} (hs : Dense (Submodule.span 𝕜 s : Set M.V))
    (W : Submodule 𝕜 M.adjointable) (hw : IsClosed (W : Set M.adjointable))
    (hr : ∀ x ∈ s, ∀ y ∈ s, R x y ∈ W) (x y : M.V) : R x y ∈ W := by
  have h₁ (x : M.V) (hx : x ∈ s) (y : M.V) : R x y ∈ W := by
    apply closure_minimal (s := (Submodule.span 𝕜 s : Set M.V)) _
        (hw.preimage (continuous_adjRankOne_right M x)) (hs y)
    intro z hz
    change R x z ∈ W
    induction hz using Submodule.span_induction with
    | mem z hz => exact hr x hx z hz
    | zero => rw [adjRankOne_zero_right]; exact W.zero_mem
    | add u v _ _ hu hv => rw [adjRankOne_add_right]; exact W.add_mem hu hv
    | smul r u _ hu => rw [adjRankOne_smul_right]; exact W.smul_mem _ hu
  apply closure_minimal (s := (Submodule.span 𝕜 s : Set M.V)) _
    (hw.preimage (continuous_adjRankOne_left M y)) (hs x)
  intro z hz
  change R z y ∈ W
  induction hz using Submodule.span_induction with
  | mem z hz => exact h₁ z hz y
  | zero => rw [adjRankOne_zero_left]; exact W.zero_mem
  | add u v _ _ hu hv => rw [adjRankOne_add_left]; exact W.add_mem hu hv
  | smul r u _ hu => rw [adjRankOne_smul_left]; exact W.smul_mem _ hu

theorem adjRankOne_mem_closed_of_dense_map_right {A : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    (f : A →L[𝕜] M.V) {s : Set A} (hs : Dense (Submodule.span 𝕜 s : Set A))
    (W : Submodule 𝕜 M.adjointable) (hw : IsClosed (W : Set M.adjointable))
    (x : M.V) (h : ∀ y ∈ s, R x (f y) ∈ W) (y : A) : R x (f y) ∈ W := by
  apply closure_minimal (s := (Submodule.span 𝕜 s : Set A)) _
    (hw.preimage ((continuous_adjRankOne_right M x).comp f.continuous)) (hs y)
  intro z hz
  change R x (f z) ∈ W
  induction hz using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => rw [map_zero,adjRankOne_zero_right]; exact W.zero_mem
  | add u v _ _ hu hv => rw [map_add,adjRankOne_add_right]; exact W.add_mem hu hv
  | smul r u _ hu => rw [map_smul,adjRankOne_smul_right]; exact W.smul_mem _ hu

end Generic

section Compact
universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action)

local notation "M" => E.hilbert
local notation "K" => compact E
local notation "R" => compactRankOne E

theorem compactRankOne_dense : Dense (Submodule.span 𝕜 (Set.range fun p : (M).V × (M).V => R p.1 p.2) : Set K) := by
  let S := Submodule.span 𝕜 (Set.range fun p : (M).V × (M).V => R p.1 p.2)
  let l : K →ₗ[𝕜] (M).adjointable := (compact E).toNonUnitalSubalgebra.toSubmodule.subtype
  have e : Subtype.val '' (S : Set K) =
      (Submodule.span 𝕜 (Set.range fun p : (M).V × (M).V => (M).adjointableRankOne p.1 p.2) : Set (M).adjointable) := by
    change ((S.map l : Submodule 𝕜 (M).adjointable) : Set (M).adjointable) = _
    rw [show S = Submodule.span 𝕜 (Set.range fun p : (M).V × (M).V => R p.1 p.2) from rfl,
      Submodule.map_span, ← Set.range_comp]
    rfl
  intro a
  change a ∈ closure (S : Set K)
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,e]
  exact ((M).mem_closure_adjointableRankOne a.val).mpr a.property

theorem compactRankOne_mem_closed_of_dense {s : Set (M).V} (hs : Dense (Submodule.span 𝕜 s : Set (M).V))
    (W : Submodule 𝕜 K) (hw : IsClosed (W : Set K))
    (hr : ∀ x ∈ s, ∀ y ∈ s, R x y ∈ W) (x y : (M).V) : R x y ∈ W := by
  let l : K →ₗ[𝕜] (M).adjointable := (compact E).toNonUnitalSubalgebra.toSubmodule.subtype
  let W' := W.map l
  have hl : Isometry l := AddMonoidHomClass.isometry_of_norm l (fun _ => rfl)
  have hw' : IsClosed (W' : Set (M).adjointable) := by
    change IsClosed (l '' (W : Set K))
    exact hl.isClosedEmbedding.isClosedMap _ hw
  have hr' (x : (M).V) (hx : x ∈ s) (y : (M).V) (hy : y ∈ s) : (M).adjointableRankOne x y ∈ W' :=
    ⟨R x y,hr x hx y hy,rfl⟩
  obtain ⟨z,hz,h⟩ := adjRankOne_mem_closed_of_dense M hs W' hw' hr' x y
  have he : z = R x y := Subtype.ext h
  exact he ▸ hz

end Compact

end Bost.Criterion.Universal
