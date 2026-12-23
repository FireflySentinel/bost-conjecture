module

public import Bost.Criterion.Universal.StabilizationEmbedding
public import Bost.Criterion.Universal.ModuleEmbeddingFull
public import Bost.Criterion.Universal.Stabilization

@[expose] public noncomputable section

open CategoryTheory Set Topology TopologicalSpace ContinuousLinearMap

namespace Bost.Criterion.Universal

open KK Analytic Statement

universe u v

set_option backward.isDefEq.respectTransparency false

section Density

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X : Obj.{u} 𝕜 G} {E N : EquivariantHilbertModule.{u} X.alg.action}
  [E.StronglyContinuous] [N.StronglyContinuous] [SeparableSpace E.hilbert.V] [SeparableSpace N.hilbert.V]

private def equivHomCLM {A B : Obj.{u} 𝕜 G} (f : EquivHom A B) :
    A.alg.carrier →L[𝕜] B.alg.carrier :=
  { toFun := f.toHom
    map_add' := map_add f.toHom
    map_smul' := map_smul f.toHom
    cont := AddMonoidHomClass.continuous_of_bound f.toHom 1
      (fun x => (f.norm_le x).trans_eq (one_mul _).symm) }

private def equivHomEqSubmodule {A B : Obj.{u} 𝕜 G} (f g : EquivHom A B) :
    Submodule 𝕜 A.alg.carrier := (equivHomCLM f - equivHomCLM g).ker

private theorem equivHomEqSubmodule_closed {A B : Obj.{u} 𝕜 G} (f g : EquivHom A B) :
    IsClosed (equivHomEqSubmodule f g : Set A.alg.carrier) :=
  (equivHomCLM f - equivHomCLM g).isClosed_ker

private theorem equivHomEqSubmodule_mem {A B : Obj.{u} 𝕜 G} (f g : EquivHom A B) (x : A.alg.carrier) :
    x ∈ equivHomEqSubmodule f g ↔ f.toHom x = g.toHom x := sub_eq_zero

private theorem compactMaps_eq_of_dense {D : Set E.hilbert.V}
    (hD : Dense (Submodule.span 𝕜 D : Set E.hilbert.V))
    (f g : EquivHom (compactObj E) (compactObj N))
    (hfg : ∀ x ∈ D, ∀ y ∈ D, f.toHom (compactRankOne E x y) = g.toHom (compactRankOne E x y)) :
    f = g := by
  apply EquivHom.ext
  let L : Submodule 𝕜 (compact E) := equivHomEqSubmodule f g
  have hclosed : IsClosed (L : Set (compact E)) := equivHomEqSubmodule_closed f g
  intro S
  have h (x y : E.hilbert.V) : compactRankOne E x y ∈ L :=
    compactRankOne_mem_closed_of_dense E hD L hclosed
      (fun x hx y hy => (equivHomEqSubmodule_mem f g _).mpr (hfg x hx y hy)) x y
  have hs : S ∈ L :=
    closure_minimal (Submodule.span_le.mpr (by rintro _ ⟨⟨x,y⟩,rfl⟩; exact h x y))
      hclosed (compactRankOne_dense E S)
  exact (equivHomEqSubmodule_mem f g S).mp hs

end Density

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (V W : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G)

local notation "B" => X.alg.carrier
local notation "E" => stabilizationModule V X
local notation "N" => stabilizationModule W X
local notation "M" => Analytic.EquivariantHilbertModule.hilbert E
local notation "T" => tmul (𝕜 := 𝕜) B V.H

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem stabilization_inner_dense :
    Dense (Submodule.span 𝕜 (Set.range fun z : (M).V × (M).V => (M).inner z.1 z.2) : Set B) := by
  intro b
  refine closure_mono ?_ (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 b)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,b⟩,rfl⟩
  refine Submodule.subset_span ⟨⟨create V X (star a),create V X (star b)⟩, ?_⟩
  exact (create_inner V X (star a) (star b)).trans (congrArg (· * star b) (star_star a))

theorem stabilization_isCorner_kk_iso
    (f : EquivHom (stabilization V X) (stabilization W X)) (hf : IsCorner V W X f) :
    IsIso (ofHom f) := by
  obtain ⟨i,hi,hr⟩ := hf
  let I := StabilizationEmbedding.tensorEmbedding X V W i hi
  let g : EquivHom (stabilization V X) (stabilization W X) := I.corner
  have hg : ∀ v w a b, g.toHom (tensorRank V X v w a b) = tensorRank W X (i v) (i w) a b := by
    intro v w a b
    have h := I.amplifyCLM_rankOne (T v a) (T w b)
    have hv := StabilizationEmbedding.tensorMap_tmul X V W i v a
    have hw := StabilizationEmbedding.tensorMap_tmul X V W i w b
    have hh := h.trans (congrArg₂ (N).hilbert.rankOne hv hw)
    apply Subtype.ext
    apply Subtype.ext
    exact hh
  have eq (x : (M).V) (hx : x ∈ Set.range fun p : V.H × B => T p.1 p.2)
      (y : (M).V) (hy : y ∈ Set.range fun p : V.H × B => T p.1 p.2) :
      f.toHom (compactRankOne E x y) = g.toHom (compactRankOne E x y) := by
    obtain ⟨⟨v,a⟩,rfl⟩ := hx
    obtain ⟨⟨w,b⟩,rfl⟩ := hy
    have h := (hr v w a b).trans (hg v w a b).symm
    exact h
  have hfg := compactMaps_eq_of_dense (dense_span_tmul (𝕜 := 𝕜) B V.H) f g eq
  rw [hfg]
  exact I.corner_isIso_of_full (module_countablyGenerated W X) (stabilization_inner_dense V X)

end Bost.Criterion.Universal
