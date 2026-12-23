module

public import Bost.LocallyCompact.RegularRepresentation

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact


variable {𝕜 G A H : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [R1Space G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [SFinite μ]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)

local notation "R" => reducedHaarSubalgebra α μ ρ hρ

local instance reducedNormedRing : NonUnitalNormedRing ↥R :=
  NonUnitalSubalgebra.nonUnitalNormedRing R

local instance reducedAddCommMonoid : AddCommMonoid ↥R :=
  (reducedNormedRing (α := α) (μ := μ) (ρ := ρ) (hρ := hρ)).toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

local instance reducedAddMonoid : AddMonoid ↥R :=
  (reducedAddCommMonoid (α := α) (μ := μ) (ρ := ρ) (hρ := hρ)).toAddMonoid

local instance reducedModule : Module 𝕜 ↥R :=
  Submodule.module (R).toSubmodule

instance instIsScalarTowerReducedHaarSubalgebra : IsScalarTower 𝕜 ↥R ↥R where
  smul_assoc c a b := Subtype.ext (ContinuousLinearMap.ext fun z => by
    change c • a.val (b.val z) = c • a.val (b.val z)
    rfl)

instance instSMulCommClassReducedHaarSubalgebra : SMulCommClass 𝕜 ↥R ↥R where
  smul_comm c x y := Subtype.ext (ContinuousLinearMap.ext fun z => by
    change c • x.val (y.val z) = x.val (c • y.val z)
    exact (map_smul x.val c (y.val z)).symm)

instance instCompleteSpaceReducedHaarSubalgebra : CompleteSpace ↥R :=
  (NonUnitalSubalgebra.isClosed_topologicalClosure _).completeSpace_coe

end Bost.LocallyCompact
