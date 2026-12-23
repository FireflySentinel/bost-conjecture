module

public import Bost.LocallyCompact.HaarSubgroupAlgebra
public import Bost.Analytic.NonUnitalFiniteCornerK

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.LocallyCompact

open Analytic CosetGraph


variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G) [IsHaarMeasure μ] [SigmaFinite μ]
  (U : OpenSubgroup (ComponentQuotient G))

abbrev liftGeneratedStage (C : TopologicalSpace.Compacts (ComponentQuotient G)) : OpenSubgroup G :=
  liftOpenSubgroup G (generatedOpenSubgroup U C)

def liftGeneratedAlgebra (C : TopologicalSpace.Compacts (ComponentQuotient G)) :=
  subgroupCrossedProduct (liftGeneratedStage U C) α (μ := μ)

instance (C : TopologicalSpace.Compacts (ComponentQuotient G)) : NonUnitalNormedRing (liftGeneratedAlgebra α μ U C) :=
  subgroupCrossedProductNormedRing (μ := μ) (liftGeneratedStage U C) α

instance (C : TopologicalSpace.Compacts (ComponentQuotient G)) : NormedSpace 𝕜 (liftGeneratedAlgebra α μ U C) :=
  subgroupCrossedProductNormedSpace (μ := μ) (liftGeneratedStage U C) α

instance (C : TopologicalSpace.Compacts (ComponentQuotient G)) : CompleteSpace (liftGeneratedAlgebra α μ U C) :=
  subgroupCrossedProductCompleteSpace (μ := μ) (liftGeneratedStage U C) α

instance (C : TopologicalSpace.Compacts (ComponentQuotient G)) :
    IsScalarTower 𝕜 (liftGeneratedAlgebra α μ U C) (liftGeneratedAlgebra α μ U C) :=
  subgroupCrossedProductIsScalarTower (μ := μ) (liftGeneratedStage U C) α

instance (C : TopologicalSpace.Compacts (ComponentQuotient G)) :
    SMulCommClass 𝕜 (liftGeneratedAlgebra α μ U C) (liftGeneratedAlgebra α μ U C) :=
  subgroupCrossedProductSMulCommClass (μ := μ) (liftGeneratedStage U C) α

def liftGeneratedEmbedding (C : TopologicalSpace.Compacts (ComponentQuotient G)) :
    liftGeneratedAlgebra α μ U C →ₙₐ[𝕜] HaarCrossedProduct α μ :=
  openSubgroupEmbedding (liftGeneratedStage U C) α

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [LocallyCompactSpace G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem liftGeneratedEmbedding_isometry (C : TopologicalSpace.Compacts (ComponentQuotient G)) :
    Isometry (liftGeneratedEmbedding α μ U C) :=
  openSubgroupEmbedding_isometry (μ := μ) (liftGeneratedStage U C) α

def liftGeneratedKMap (C : TopologicalSpace.Compacts (ComponentQuotient G)) (j : ℤ) :
    NonUnitalK 𝕜 (I := liftGeneratedAlgebra α μ U C) j →+
      NonUnitalK 𝕜 (I := HaarCrossedProduct α μ) j :=
  nonUnitalKComparisonMap (𝕜 := 𝕜) (E := liftGeneratedAlgebra α μ U C)
    (R := HaarCrossedProduct α μ) (liftGeneratedEmbedding α μ U C)
    (liftGeneratedEmbedding_isometry α μ U C).isEmbedding.continuous j

abbrev CompactIndices (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  TopologicalSpace.Compacts (ComponentQuotient G)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [LocallyCompactSpace G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem liftGeneratedEmbedding_range_mono {C D : CompactIndices G} (h : C ≤ D) :
    (liftGeneratedEmbedding α μ U C).range ≤ (liftGeneratedEmbedding α μ U D).range := by
  have hh : (liftGeneratedStage U C).toSubgroup ≤ (liftGeneratedStage U D).toSubgroup :=
    fun g hg => generatedOpenSubgroup_mono U h (show componentProjection G g ∈ _ from hg)
  exact range_openSubgroupEmbedding_mono (μ := μ) (liftGeneratedStage U C) α hh

private def finiteStageCorner (D : Finset (CompactIndices G)) : NonUnitalSubalgebra 𝕜 (HaarCrossedProduct α μ) :=
  (liftGeneratedEmbedding α μ U (D.sup id)).range

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [LocallyCompactSpace G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
private theorem finiteStageCorner_mono : Monotone (finiteStageCorner α μ U) :=
  fun _ _ h => liftGeneratedEmbedding_range_mono α μ U (Finset.sup_mono h)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [LocallyCompactSpace G] [T2Space G] [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
private theorem finiteStageCorner_closed (D : Finset (CompactIndices G)) :
    IsClosed (finiteStageCorner α μ U D : Set (HaarCrossedProduct α μ)) :=
  (liftGeneratedEmbedding_isometry α μ U (D.sup id)).isClosedEmbedding.isClosed_range

omit [IsScalarTower ℝ 𝕜 A] in
omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
private theorem finiteStageCorner_dense : Dense (⋃ D, (finiteStageCorner α μ U D : Set (HaarCrossedProduct α μ))) := by
  apply (dense_iUnion_liftGeneratedStage (μ := μ) α U).mono
  intro a ha
  obtain ⟨C, hC⟩ := mem_iUnion.mp ha
  refine mem_iUnion.mpr ⟨{C}, ?_⟩
  have he : ({C} : Finset (CompactIndices G)).sup id = C := Finset.sup_singleton
  change a ∈ range (liftGeneratedEmbedding α μ U (({C} : Finset (CompactIndices G)).sup id))
  rw [he]
  exact hC

private theorem exists_nonUnitalK_at_finiteStage (j : ℤ)
    (x : NonUnitalK 𝕜 (I := HaarCrossedProduct α μ) j) :
    ∃ (D : Finset (CompactIndices G))
      (y : NonUnitalK 𝕜 (I := liftGeneratedAlgebra α μ U (D.sup id)) j),
      liftGeneratedKMap α μ U (D.sup id) j y = x := by
  have he (D : Finset (CompactIndices G)) : Topology.IsEmbedding (liftGeneratedEmbedding α μ U (D.sup id)) :=
    (liftGeneratedEmbedding_isometry α μ U (D.sup id)).isEmbedding
  exact exists_nonUnitalKComparisonMap_eq_of_finiteCorners
    (𝕜 := 𝕜) (A := HaarCrossedProduct α μ) (X := CompactIndices G)
    (finiteStageCorner α μ U) (finiteStageCorner_mono α μ U) (finiteStageCorner_closed α μ U)
    (finiteStageCorner_dense α μ U)
    (fun D => liftGeneratedAlgebra α μ U (D.sup id))
    (fun D => liftGeneratedEmbedding α μ U (D.sup id)) he (fun _ _ ha => ha) j x

theorem exists_nonUnitalK_at_liftGeneratedStage (j : ℤ)
    (x : NonUnitalK 𝕜 (I := HaarCrossedProduct α μ) j) :
    ∃ (C : TopologicalSpace.Compacts (ComponentQuotient G))
      (y : NonUnitalK 𝕜 (I := liftGeneratedAlgebra α μ U C) j),
      liftGeneratedKMap α μ U C j y = x := by
  obtain ⟨D, y, hy⟩ := exists_nonUnitalK_at_finiteStage α μ U j x
  exact ⟨D.sup id, y, hy⟩

theorem nonUnitalK_subsingleton_of_liftGeneratedStages (j : ℤ)
    (hzero : ∀ C, Subsingleton (NonUnitalK 𝕜 (I := liftGeneratedAlgebra α μ U C) j)) :
    Subsingleton (NonUnitalK 𝕜 (I := HaarCrossedProduct α μ) j) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨C, y, hy⟩ := exists_nonUnitalK_at_liftGeneratedStage α μ U j x
  rw [(hzero C).elim y 0, map_zero] at hy
  exact hy.symm

def liftGeneratedTransition {C D : CompactIndices G} (h : C ≤ D) :
    liftGeneratedAlgebra α μ U C →ₙₐ[𝕜] liftGeneratedAlgebra α μ U D :=
  factorThroughRange (liftGeneratedEmbedding α μ U C) (liftGeneratedEmbedding α μ U D)
    (liftGeneratedEmbedding_isometry α μ U D).injective (liftGeneratedEmbedding_range_mono α μ U h)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [LocallyCompactSpace G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem liftGeneratedEmbedding_comp_transition {C D : CompactIndices G} (h : C ≤ D) :
    (liftGeneratedEmbedding α μ U D).comp (liftGeneratedTransition α μ U h) =
      liftGeneratedEmbedding α μ U C :=
  comp_factorThroughRange _ _ _ _

omit [IsScalarTower ℝ 𝕜 A] in
omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [LocallyCompactSpace G] [T2Space G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem liftGeneratedTransition_isometry {C D : CompactIndices G} (h : C ≤ D) :
    Isometry (liftGeneratedTransition α μ U h) := by
  refine Isometry.of_dist_eq fun x y => ?_
  calc
    dist (liftGeneratedTransition α μ U h x) (liftGeneratedTransition α μ U h y) =
      dist ((liftGeneratedEmbedding α μ U D).comp (liftGeneratedTransition α μ U h) x)
        ((liftGeneratedEmbedding α μ U D).comp (liftGeneratedTransition α μ U h) y) :=
          ((liftGeneratedEmbedding_isometry α μ U D).dist_eq _ _).symm
    _ = dist x y := by
      rw [liftGeneratedEmbedding_comp_transition α μ U h]
      exact (liftGeneratedEmbedding_isometry α μ U C).dist_eq _ _

omit [BottData
  𝕜] [NeZero
  (BottData.d 𝕜)] [LocallyCompactSpace G] [T2Space G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem continuous_liftGeneratedTransition {C D : CompactIndices G} (h : C ≤ D) :
    Continuous (liftGeneratedTransition α μ U h) :=
  (liftGeneratedTransition_isometry α μ U h).continuous

end Bost.LocallyCompact
