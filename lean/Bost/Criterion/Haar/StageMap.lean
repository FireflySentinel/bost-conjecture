module

public import Bost.Criterion.Haar.Top
public import Bost.KK.Orbit.InducedSpace

@[expose] public noncomputable section

namespace Bost.Criterion.Haar.Top

open CategoryTheory KK Statement Analytic LocallyCompact

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {A B : Obj.{u} 𝕜 G}
    {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]

attribute [local instance] group

open Set
open scoped Pointwise ZeroAtInfty

variable {T : Type u} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
    [SecondCountableTopology T] [MulAction G T] [ContinuousSMul G T]
    {R : Type u} [TopologicalSpace R] [T2Space R] [LocallyCompactSpace R]
    [SecondCountableTopology R] [MulAction G R] [ContinuousSMul G R]
    {Y : CocompactSubspace G S} {Z : CocompactSubspace G T}
    {W : CocompactSubspace G R}

structure StageMap (Y : CocompactSubspace G S) (Z : CocompactSubspace G T) where
  map : C(Y,Z)
  equivariant : ∀ (g : G) (x : Y), map (g • x) = g • map x

namespace StageMap

def inclusion {Y' : CocompactSubspace G S} (h : Y ≤ Y') : StageMap Y Y' where
  map := (CocompactSubspace.restrict h).toContinuousMap
  equivariant _ _ := rfl

def thenMap (f : StageMap Y Z) (g : StageMap Z W) : StageMap Y W where
  map := g.map.comp f.map
  equivariant s x := by
    change g.map (f.map (s • x)) = s • g.map (f.map x)
    rw [f.equivariant, g.equivariant]

variable [ProperSMul G S] [ProperSMul G T]

def properMap (f : StageMap Y Z) : CocompactMap Y Z where
  toContinuousMap := f.map
  cocompact_tendsto' := by
    apply (isProperMap_iff_tendsto_cocompact.mp
      (Orbit.isProperMap_of_cocompact_equivariant f.map f.map.continuous f.equivariant ?_)).2
    obtain ⟨K,hK,h⟩ := Y.exists_isCompact_cover
    refine ⟨K,hK,fun x _ => ?_⟩
    obtain ⟨g,hg⟩ := h x
    exact ⟨g,mem_univ _,g⁻¹ • x,hg,smul_inv_smul g x⟩

def pull (f : StageMap Y Z) : EquivHom (spaceObj 𝕜 Z) (spaceObj 𝕜 Y) where
  toHom := {
    toNonUnitalAlgHom := ZeroAtInftyContinuousMap.compNonUnitalAlgHom f.properMap
    map_star' := fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl }
  equivariant g a := by
    change C₀(Z,𝕜) at a
    apply ZeroAtInftyContinuousMap.ext
    intro y
    change a (g⁻¹ • f.map y) = a (f.map (g⁻¹ • y))
    rw [f.equivariant]

omit [T2Space G] [SecondCountableTopology G] in
theorem pull_inclusion {Y' : CocompactSubspace G S} (h : Y ≤ Y') :
    (inclusion h).pull (𝕜 := 𝕜) = restrict h := by
  rfl

omit [ProperSMul G S] in
theorem pull_thenMap [ProperSMul G R] (f : StageMap Y Z) (g : StageMap Z W) :
    ofHom ((f.thenMap g).pull (𝕜 := 𝕜)) = ofHom g.pull ≫ ofHom f.pull := by
  rw [← ofHom_comp]
  rfl

end StageMap

end Bost.Criterion.Haar.Top
