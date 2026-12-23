module

public import Bost.CoefficientAssembly.CrossedSurjectivity
public import Bost.CoefficientAssembly.Subgroup
public import Bost.CrossedProduct.Approximation
public import Bost.TopK.PeriodicityMap

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy Matrix.Norms.Operator
open Bost.Spec GenLoop

namespace Bost.CoefficientAssembly

open TopK CrossedProduct

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}
  {ι N : Type} [Fintype ι] [DecidableEq ι]

def extendCrossedCube (H : Subgroup G) (x : Proper.Simplex H) (y : Proper.Simplex G)
    (p : CrossedCubes (α.restrict H.subtype) x ι N) : CrossedCubes α y ι N :=
  Spec.post (extendCrossedProj α H) (continuous_extendCrossedProj α H)
    (extendCrossedProj_base α H x y) p

omit [BottData 𝕜] in
theorem crossedImage_extend (H : Subgroup G) (x : Proper.Simplex H) (y : Proper.Simplex G)
    (p : CrossedCubes (α.restrict H.subtype) x ι N) :
    crossedImage (extendCrossedCube H x y p) =
      TopK.onCubes (continuousSubgroupInclusion α H) (crossedImage p) :=
  GenLoop.ext _ _ fun u => crossedUnposition_extend α H (p u)

section Approximation

variable (p : TopK.Cubes (CrossedProduct α) ι N)

abbrev CubeApproximation :=
  ExponentialApproximation α (fun x => (p x).val) (Cube.boundary N)

omit [BottData 𝕜] in
theorem exists_cubeApproximation : Nonempty (CubeApproximation p) := by
  obtain ⟨d, _⟩ := exists_exponentialApproximation p.val.continuous.subtype_val
    (fun x => (p x).property) (Cube.boundary N) ({1} : Finset G) (by
      intro x hx i j g hg
      have h := congrArg Subtype.val (p.property x hx)
      rw [h]
      have hg' : g ≠ 1 := fun he => hg (Finset.mem_singleton.mpr he)
      rcases i with i | i <;> rcases j with j | j <;> simp [TopK.reference, base, Matrix.one_apply]
      split <;> simp [CrossedProduct.one_apply, hg'])
  exact ⟨d⟩

variable {p} (d : CubeApproximation p)

omit [BottData 𝕜] in
theorem compactIncludeMatrix_injective (H : Subgroup G) :
    Function.Injective (includeMatrix (ι := ι ⊕ ι) α H) := by
  intro p q hpq
  apply Matrix.ext
  intro i j
  exact (isometry_mapDomain (α := α) H.subtype H.subtype_injective).injective
    (congrArg (fun m : Matrix (ι ⊕ ι) (ι ⊕ ι) (CrossedProduct α) => m i j) hpq)

def approximationCube : TopK.Cubes (CrossedProduct (α.restrict d.subgroup.subtype)) ι N :=
  ⟨⟨fun x => ⟨d.family x, d.idempotent_family x⟩, d.continuous_family.subtype_mk _⟩, by
    intro x hx
    apply Subtype.ext
    apply compactIncludeMatrix_injective d.subgroup
    change includeMatrix α d.subgroup (d.family x) =
      includeMatrix α d.subgroup (TopK.reference _ ι).val
    rw [← d.finish x, d.fixed x hx 1]
    exact (congrArg Subtype.val (p.property x hx)).trans
      (TopK.onBase (continuousSubgroupInclusion α d.subgroup)).symm⟩

omit [BottData 𝕜] in
theorem approximationCube_homotopic :
    GenLoop.Homotopic p (TopK.onCubes (continuousSubgroupInclusion α d.subgroup) (approximationCube d)) := by
  refine post_hom (fun w => ⟨d.homotopy w, d.idempotent_homotopy w⟩)
    (d.continuous_homotopy.subtype_mk _) (fun x => Subtype.ext (d.start x))
    (fun x => Subtype.ext (d.finish x)) ?_
  intro t x hx
  exact Subtype.ext ((d.fixed x hx t).trans (congrArg Subtype.val (p.property x hx)))

end Approximation

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

theorem subgroup_classAt_mem_range_crossedAssembly (H : Subgroup G) (x : Proper.Simplex H)
    (j : ℤ) (a : ℕ) (p : CrossedCubes (α.restrict H.subtype) x ι (axis 𝕜 j (a + 1))) :
    TopK.map (continuousSubgroupInclusion α H) j (TopK.classAt a (crossedImage p)) ∈
      Set.range (crossedAssembly α j) := by
  rw [TopK.map_classAt, ← crossedImage_extend H x (Proper.center (⊥ : Subgroup G)).val]
  exact classAt_mem_range_crossedAssembly j a (extendCrossedCube H x _ p)

theorem map_mem_range_crossedAssembly (H : Subgroup G) (j : ℤ)
    {x : TopK.K 𝕜 (CrossedProduct (α.restrict H.subtype)) j}
    (hx : x ∈ Set.range (crossedAssembly (α.restrict H.subtype) j)) :
    TopK.map (continuousSubgroupInclusion α H) j x ∈ Set.range (crossedAssembly α j) := by
  obtain ⟨y, rfl⟩ := hx
  let S := crossedSystem (α.restrict H.subtype) (Proper.center (⊥ : Subgroup H)).val
  change S.Limit j at y
  induction y using AddCommGroup.DirectLimit.induction_on with
  | ih a y =>
    obtain ⟨p, rfl⟩ := S.represents y
    change TopK.map (continuousSubgroupInclusion α H) j
      (S.evaluate j (AddCommGroup.DirectLimit.of _ _ a (S.element p))) ∈ _
    rw [BottSystem.evaluate, AddCommGroup.DirectLimit.map_apply_of]
    change TopK.map (continuousSubgroupInclusion α H) j (TopK.classOf (crossedImage p)) ∈ _
    rw [← TopK.classAt_family]
    exact subgroup_classAt_mem_range_crossedAssembly H _ j a p

end Bost.CoefficientAssembly
