module

public import Bost.Criterion.Haar.StageHomotopy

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

variable [ProperSMul G S] [ProperSMul G T]

local notation "I" => unitInterval

namespace StageMap

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul G S] [T2Space T] [LocallyCompactSpace T] [SecondCountableTopology T] [ContinuousSMul G T] [IsTopologicalGroup G] [ProperSMul G S] in
theorem exists_target (H : C(I × Y,T))
    (hH : ∀ t (g : G) (y : Y), H (t,g • y) = g • H (t,y)) :
    ∃ Z : CocompactSubspace G T, ∀ p, H p ∈ Z := by
  obtain ⟨D,hD,hcov⟩ := Y.exists_isCompact_cover
  obtain ⟨V,hV⟩ := CocompactSubspace.exists_le_of_isCompact (G := G)
    ((isCompact_univ.prod hD).image H.continuous)
  refine ⟨V,?_⟩
  rintro ⟨t,y⟩
  obtain ⟨g,hg⟩ := hcov y
  have he := V.smul_mem g (hV ⟨(t,g⁻¹ • y),⟨mem_univ _,hg⟩,rfl⟩)
  rwa [← hH,smul_inv_smul] at he

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [T2Space T] [LocallyCompactSpace T] [SecondCountableTopology T] [ContinuousSMul G T] [IsTopologicalGroup G] in
theorem exists_map (Y : CocompactSubspace G S) (hT : IsEGModel G T) :
    ∃ Z : CocompactSubspace G T, Nonempty (StageMap Y Z) := by
  obtain ⟨f,hf⟩ := (hT Y).1
  obtain ⟨Z,hZ⟩ := exists_target (f.comp (⟨Prod.snd,continuous_snd⟩ : C(I × Y,Y))) (fun _ => hf)
  exact ⟨Z, ⟨⟨⟨fun y => ⟨f y,hZ (0,y)⟩,f.continuous.subtype_mk _⟩,
    fun g y => Subtype.ext (hf g y)⟩⟩⟩

def asMap (f : StageMap Y Z) : C(Y,T) :=
  ⟨fun y => f.map y,continuous_subtype_val.comp f.map.continuous⟩

theorem classifying {Z' : CocompactSubspace G T} (hT : IsEGModel G T)
    (f : StageMap Y Z) (f' : StageMap Y Z') (x : spaceObj 𝕜 Y ⟶ A) :
    stage Z A (ofHom f.pull ≫ x) = stage Z' A (ofHom f'.pull ≫ x) := by
  obtain ⟨H,hH⟩ := (hT Y).2 f.asMap f'.asMap
    (fun g y => congrArg Subtype.val (f.equivariant g y))
    (fun g y => congrArg Subtype.val (f'.equivariant g y))
  obtain ⟨V,hV⟩ := exists_target H.toContinuousMap hH
  let U := V ⊔ (Z ⊔ Z')
  have hl : Z ≤ U := le_sup_left.trans le_sup_right
  have hr : Z' ≤ U := le_sup_right.trans le_sup_right
  let L : C(I × Y,U) :=
    ⟨fun p => ⟨H p,(show V ≤ U from le_sup_left) (hV p)⟩,H.continuous.subtype_mk _⟩
  have e := pull_homotopic (𝕜 := 𝕜) (f.thenMap (inclusion hl)) (f'.thenMap (inclusion hr))
    L (fun t g y => Subtype.ext (hH t g y))
    (fun y => Subtype.ext (H.apply_zero y)) (fun y => Subtype.ext (H.apply_one y))
  rw [pull_thenMap, pull_thenMap, pull_inclusion, pull_inclusion] at e
  rw [step hl, step hr, ← Category.assoc, ← Category.assoc, e]

end StageMap

end Bost.Criterion.Haar.Top
