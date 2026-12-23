module

public import Bost.Criterion.Haar.Basis
public import Bost.Criterion.Haar.RankSpan

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open Universal ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G)

set_option backward.isDefEq.respectTransparency false

local notation "B" => X.alg.carrier
local notation "M" => hilb (𝕜 := 𝕜) B V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact (E)

local notation "H₁" => {z : V.H // ‖z‖ = 1}
local notation "T" => tmul (𝕜 := 𝕜) B V.H

open scoped InnerProductSpace

variable {ι : Type*} (b : HilbertBasis ι 𝕜 V.H)

def basisVectors : Set (M).V := {x | ∃ i a, (T) (b i) a = x}

theorem dense_basisVectors : Dense (Submodule.span 𝕜 (basisVectors V X b) : Set (M).V) := by
  let W := Submodule.span 𝕜 (basisVectors V X b)
  have h (v : V.H) (a : B) : (T) v a ∈ W.topologicalClosure := by
    let L := (T).flip a
    have he : Submodule.span 𝕜 (Set.range b) ≤ W.topologicalClosure.comap L.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact W.le_topologicalClosure (Submodule.subset_span ⟨i,a,rfl⟩)
    have hv : v ∈ closure (Submodule.span 𝕜 (Set.range b) : Set V.H) := by
      rw [← Submodule.topologicalClosure_coe,b.dense_span]
      exact Submodule.mem_top
    exact closure_minimal (fun z hz => he hz)
      (W.isClosed_topologicalClosure.preimage L.continuous) hv
  have hw : Submodule.span 𝕜 (Set.range fun p : V.H × B => (T) p.1 p.2) ≤ W.topologicalClosure :=
    Submodule.span_le.mpr (by rintro _ ⟨⟨v,a⟩,rfl⟩; exact h v a)
  intro x
  change x ∈ W.topologicalClosure
  exact closure_minimal (fun z hz => hw hz) W.isClosed_topologicalClosure
    (dense_span_tmul (𝕜 := 𝕜) B V.H x)

def compactInclusion : K →ₗ[𝕜] ((M).V →L[𝕜] (M).V) where
  toFun a := a.val.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compactInclusion_isometry : Isometry (compactInclusion V X) :=
  AddMonoidHomClass.isometry_of_norm _ (fun _ => rfl)

theorem basisFamily_spans : (basisFamily V X b).Spans := by
  let S := Submodule.span 𝕜 (basisFamily V X b).coordinates
  let U := compactInclusion V X
  let W := S.topologicalClosure.map U
  let : CompleteSpace (K) := (@Universal.compactObj 𝕜 _ G _ _ X (stabilizationModule V X)
    (moduleContinuous V X) (moduleSeparable V X)).alg.complete
  have hU : Topology.IsClosedEmbedding U := (compactInclusion_isometry V X).isClosedEmbedding
  have hw : IsClosed (W : Set ((M).V →L[𝕜] (M).V)) :=
    hU.isClosedMap S.topologicalClosure S.isClosed_topologicalClosure
  have h : (M).compactOperators ≤ W := by
    apply compact_of_rankOne_dense (M) (dense_basisVectors V X b) W hw
    rintro _ ⟨i,a,rfl⟩ _ ⟨j,c,rfl⟩
    refine ⟨elementary V X (dir V b i) (dir V b j) (a * star c),?_,?_⟩
    · exact S.le_topologicalClosure (Submodule.subset_span ⟨i,j,a * star c,rfl⟩)
    · exact elementaryOp_rankOne V X (dir V b i) (dir V b j) a c
  intro x
  obtain ⟨y,hy,hxy⟩ := h x.property
  have e : y = x := hU.injective hxy
  subst y
  exact hy

theorem basisFamily_equivariant (i j : ι) (g : G) (a : B) :
    (basisFamily V X b).includeEntry i j (X.alg.action g a) =
      plainAction V X g ((basisFamily V X b).includeEntry i j a) :=
  elementary_action V X (dir V b i) (dir V b j) g a

end Bost.Criterion.Haar
