module

public import Bost.LocallyCompact.HaarOpenSubgroupK
public import Bost.Analytic.NonUnitalKDirectedLimit

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact


variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G) [IsHaarMeasure μ] [SigmaFinite μ]
  (U : OpenSubgroup (ComponentQuotient G))

local notation "Compacts" => TopologicalSpace.Compacts (ComponentQuotient G)

def liftGeneratedKExhaustion :
    NonUnitalKExhaustion 𝕜 Compacts (HaarCrossedProduct α μ) (liftGeneratedAlgebra α μ U) where
  embed := liftGeneratedEmbedding α μ U
  isEmbedding C := (liftGeneratedEmbedding_isometry α μ U C).isEmbedding
  range_mono := fun _ _ h => liftGeneratedEmbedding_range_mono α μ U h
  isClosed_range C := (liftGeneratedEmbedding_isometry α μ U C).isClosedEmbedding.isClosed_range
  dense_iUnion := dense_iUnion_liftGeneratedStage (μ := μ) α U

abbrev LiftGeneratedKLimit (j : ℤ) := (liftGeneratedKExhaustion α μ U).KLimit j

def liftGeneratedKLimitEquiv (j : ℤ) :=
  (liftGeneratedKExhaustion α μ U).limitEquiv j

def liftGeneratedOpenBase (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] : OpenSubgroup (ComponentQuotient G) :=
  (exists_compactOpenSubgroup (ComponentQuotient G)).choose

theorem isCompact_liftGeneratedOpenBase (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    IsCompact (liftGeneratedOpenBase G : Set (ComponentQuotient G)) :=
  (exists_compactOpenSubgroup (ComponentQuotient G)).choose_spec

def liftGeneratedOpenBaseKLimitEquiv (j : ℤ) :=
  liftGeneratedKLimitEquiv α μ (liftGeneratedOpenBase G) j

theorem subsingleton_HaarK_of_liftGeneratedStages (j : ℤ)
    (h : ∀ C : Compacts, Subsingleton (NonUnitalK 𝕜 (I := liftGeneratedAlgebra α μ U C) j)) :
    Subsingleton (NonUnitalK 𝕜 (I := HaarCrossedProduct α μ) j) :=
  (liftGeneratedKExhaustion α μ U).subsingleton_toAmbient_of_stages j h

end Bost.LocallyCompact
