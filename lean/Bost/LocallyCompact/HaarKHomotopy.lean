module

public import Bost.LocallyCompact.HaarHomotopyFamily
public import Bost.Analytic.KHomotopy

@[expose] public section

noncomputable section
open scoped Classical
open Filter MeasureTheory MeasureTheory.Measure Topology

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 : Type} {G A B T : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace T] [FirstCountableTopology T]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
  [α.StronglyContinuous] [β.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

section EndpointMaps

variable {E D : Type*} [NonUnitalNormedRing E] [NormedSpace 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]

def HomotopyKMapsAgree
    (f : Set.Icc (0 : ℝ) 1 → E →ₙₐ[𝕜] D)
    (h0 : Continuous (f 0)) (h1 : Continuous (f 1)) (j : ℤ) : Prop :=
  Bost.Analytic.nonUnitalKComparisonMap (f 0) h0 j =
    Bost.Analytic.nonUnitalKComparisonMap (f 1) h1 j

theorem homotopyKMapsAgree_of_continuous
    (f : Set.Icc (0 : ℝ) 1 → E →ₙₐ[𝕜] D)
    (h0 : Continuous (f 0)) (h1 : Continuous (f 1))
    (hf : Continuous fun z : Set.Icc (0 : ℝ) 1 × E => f z.1 z.2) (j : ℤ) :
    HomotopyKMapsAgree f h0 h1 j :=
  Bost.Analytic.nonUnitalK_map_eq_of_algHomotopy f hf j

end EndpointMaps

theorem nonUnitalK_map_eq_of_haarHomotopy
    (F : Set.Icc (0 : ℝ) 1 → A →ₙₐ[𝕜] B)
    (hF : Continuous fun p : Set.Icc (0 : ℝ) 1 × A => F p.1 p.2)
    (hNorm : ∀ t a, ‖F t a‖ ≤ ‖a‖) (hCov : ∀ t g a, F t (α g a) = β g (F t a))
    (j : ℤ) :
    HomotopyKMapsAgree (familyAt F hF (μ := μ) hCov)
      (continuous_familyAt_member F hF (μ := μ) hCov 0)
      (continuous_familyAt_member F hF (μ := μ) hCov 1) j :=
  homotopyKMapsAgree_of_continuous (familyAt F hF (μ := μ) hCov)
    (continuous_familyAt_member F hF (μ := μ) hCov 0)
    (continuous_familyAt_member F hF (μ := μ) hCov 1)
    (continuous_familyAt F hF hNorm hCov) j

end Bost.LocallyCompact.HaarCrossedProduct
