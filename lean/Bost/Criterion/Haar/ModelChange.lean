module

public import Bost.Criterion.Haar.StageEquivalence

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

open StageMap

variable (hT : IsEGModel G T)

def changeStage (A : Obj.{u} 𝕜 G) (Y : CocompactSubspace G S) :
    (spaceObj 𝕜 Y ⟶ A) →+ space T A := by
  let h := exists_map Y hT
  let Z := Classical.choose h
  let f : StageMap Y Z := Classical.choice (Classical.choose_spec h)
  exact AddMonoidHom.mk' (fun x => stage Z A (ofHom f.pull ≫ x))
    fun x y => by rw [Preadditive.comp_add,map_add]

theorem changeStage_map (f : StageMap Y Z) (x : spaceObj 𝕜 Y ⟶ A) :
    changeStage hT A Y x = stage Z A (ofHom f.pull ≫ x) :=
  classifying hT (Classical.choice (Classical.choose_spec (exists_map Y hT))) f x

theorem changeStage_step {Y' : CocompactSubspace G S} (h : Y ≤ Y') (x : spaceObj 𝕜 Y ⟶ A) :
    changeStage hT A Y' (ofHom (restrict h) ≫ x) = changeStage hT A Y x := by
  obtain ⟨Z,⟨f⟩⟩ := exists_map Y' hT
  rw [changeStage_map hT f,changeStage_map hT ((StageMap.inclusion h).thenMap f),
    pull_thenMap,pull_inclusion,Category.assoc]

def changeModel (S : Type u) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
    (hT : IsEGModel G T) (A : Obj.{u} 𝕜 G) : space S A →+ space T A :=
  fromStages (changeStage hT A) (fun h x => changeStage_step hT h x)

theorem changeModel_map (f : StageMap Y Z) (x : spaceObj 𝕜 Y ⟶ A) :
    changeModel S hT A (stage Y A x) = stage Z A (ofHom f.pull ≫ x) :=
  changeStage_map hT f x

theorem changeModel_comp (hS : IsEGModel G S) (x : space S A) :
    changeModel T hS A (changeModel S hT A x) = x := by
  refine Top.induction (P := fun z => changeModel T hS A (changeModel S hT A z) = z) ?_ x
  intro Y y
  obtain ⟨Z,⟨f⟩⟩ := exists_map Y hT
  obtain ⟨W,⟨g⟩⟩ := exists_map Z hS
  rw [changeModel_map hT f,changeModel_map hS g,← Category.assoc,← pull_thenMap]
  exact (classifying hS (f.thenMap g) (StageMap.inclusion (le_refl Y)) y).trans (step (le_refl Y) y).symm

def modelEquiv (hS : IsEGModel G S) (hT : IsEGModel G T) (A : Obj.{u} 𝕜 G) :
    space S A ≃+ space T A where
  toFun := changeModel S hT A
  invFun := changeModel T hS A
  left_inv := changeModel_comp hT hS
  right_inv := changeModel_comp hS hT
  map_add' := map_add _

end Bost.Criterion.Haar.Top
