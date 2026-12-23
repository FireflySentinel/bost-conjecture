module

public import Bost.LocallyCompact.HaarWeightedPath
public import Bost.Analytic.KHomotopy

@[expose] public section

noncomputable section
open scoped unitInterval
open MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact.WeightedHaarCrossedProduct


variable {𝕜 : Type} {G A B : Type*} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {β : IsometricAction 𝕜 G B} [β.StronglyContinuous]
    {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ] {L : ContinuousLength G}

theorem nonUnitalK_map_eq_of_weightedHaarHomotopy (f : I → A →ₙₐ[𝕜] B)
    (hf : Continuous (fun p : I × A => f p.1 p.2))
    (he : ∀ t g a, f t (α g a) = β g (f t a))
    (hn : ∀ t a, ‖f t a‖ ≤ ‖a‖) (j : ℤ) :
    nonUnitalKComparisonMap (familyAt (μ := μ) (L := L) f hf he 0)
        ((continuous_familyAt f hf he hn).comp (continuous_const.prodMk continuous_id)) j =
      nonUnitalKComparisonMap (familyAt (μ := μ) (L := L) f hf he 1)
        ((continuous_familyAt f hf he hn).comp (continuous_const.prodMk continuous_id)) j :=
  nonUnitalK_map_eq_of_algHomotopy (familyAt (μ := μ) (L := L) f hf he)
    (continuous_familyAt f hf he hn) j

omit [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [α.StronglyContinuous] in
def nonUnitalK_pathEvaluation_endpoints (j : ℤ) :=
  nonUnitalK_map_eq_of_weightedHaarHomotopy (α := sectionAction (J := I) β) (β := β) (μ := μ) (L := L)
    (pathEvalAlgHom (𝕜 := 𝕜)) continuous_pathEvalFamily pathEval_equivariant
    (fun t a => a.norm_coe_le_norm t) j

end Bost.LocallyCompact.WeightedHaarCrossedProduct
