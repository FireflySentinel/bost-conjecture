module

public import Bost.MeyerNest.WeaklyContractible
public import Bost.Criterion.Haar.Functor

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v

def vanishingK {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A]
    [SMulCommClass 𝕜 A A] [NormedSpace ℝ A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] : Prop :=
  ∀ j : ℤ, Subsingleton (NonUnitalK 𝕜 (I := HaarCrossedProduct α μ) j)

def AlmostVanishing : Prop :=
  ∀ {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G)]
    (N : Obj.{u} ℂ G), WeaklyContractible N →
    vanishingK μ N.alg.action

def WeakVanishingAt (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] : Prop :=
  ∀ (N : Obj.{u} 𝕜 G), WeaklyContractible N →
    vanishingK μ N.alg.action

end Bost.Criterion.Haar
