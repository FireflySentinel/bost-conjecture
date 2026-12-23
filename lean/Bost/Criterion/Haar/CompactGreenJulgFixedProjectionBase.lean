module

public import Bost.Criterion.Haar.CompactGreenJulgFixedProjectionStar

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

attribute [local instance] Bost.LocallyCompact.universalReducedHaarCStarAlgebra

open Analytic LocallyCompact MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [SeparableSpace B] {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]
  (c : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β)
  [c.E.StronglyContinuous] (hf : Continuous fun g : G => c.E.translate g c.operator)

local notation "τ" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local instance greenFixedProjectionBaseTrivialContinuous : (τ).StronglyContinuous := ⟨fun _ => continuous_const⟩
local instance greenFixedProjectionBaseTrivialStar : (τ).PreservesStar := ⟨fun _ _ => rfl⟩
local instance greenFixedProjectionBaseScalarOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder _
local instance greenFixedProjectionBaseScalarStarOrder : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing _
local instance greenFixedProjectionBaseRegular : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
local instance greenFixedProjectionBaseReal : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ ℂ c.E.hilbert.V
local instance greenFixedProjectionBaseTower : IsScalarTower ℝ ℂ c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local notation "R" => (UniversalReducedHaarCrossedProduct β μ)

local notation "E" => c.E
local notation "J" => c.E.haarCanonicalRectangularVector μ
local notation "M" => c.E.haarCanonicalRectangularModule μ
local notation "D" => greenDescendedCycle μ c hf
local notation "Q" => greenFixedModule μ c.E
local notation "P" => greenDescendedCutoff (G := G) μ

omit [PartialOrder B] [StarOrderedRing B] [SeparableSpace B] [β.StronglyContinuous] [β.PreservesStar] [μ.IsHaarMeasure] [IsProbabilityMeasure μ] [μ.InnerRegular] in
include hπ in
theorem greenFixedOperator_average (hF : ∀ g, c.E.translate g c.operator=c.operator) (x : Lp c.E.hilbert.V 1 μ) :
    c.operator.val (greenCutoffAverage μ c x) =
      greenCutoffAverage μ c (c.operator.val.compLpL 1 μ x) := by
  unfold greenCutoffAverage
  let T := c.operator.val.restrictScalars ℝ
  change T (∫ h, c.representation (1:ℂ) (c.E.act h⁻¹ (x h)) ∂μ)=_
  rw [← T.integral_comp_comm (greenCutoffAverage_integrable μ c x)]
  apply integral_congr_ae
  filter_upwards [c.operator.val.coeFn_compLpL x] with g hg
  change c.operator.val (c.representation (1:ℂ) (c.E.act g⁻¹ (x g)))=
    c.representation (1:ℂ) (c.E.act g⁻¹ ((c.operator.val.compLpL 1 μ x) g))
  rw [hg,hπ]
  change c.operator.val (c.E.act g⁻¹ (x g))=c.E.act g⁻¹ (c.operator.val (x g))
  have h := congrArg (fun S : c.E.hilbert.adjointable => S.val (c.E.act g⁻¹ (x g))) (hF g⁻¹)
  change c.E.act g⁻¹ (c.operator.val (c.E.act (g⁻¹)⁻¹ (c.E.act g⁻¹ (x g))))=
    c.operator.val (c.E.act g⁻¹ (x g)) at h
  rw [← c.E.act_mul,inv_mul_cancel,c.E.act_one] at h
  exact h.symm

include hπ in
theorem greenFixedOperator_commute (hF : ∀ g, c.E.translate g c.operator=c.operator) :
    Commute (D).operator (greenFixedProjection μ c hf) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  have h : ∀ x : Lp c.E.hilbert.V 1 μ,
      (D).operator.val ((greenFixedProjection μ c hf).val (J x)) =
        (greenFixedProjection μ c hf).val ((D).operator.val (J x)) := by
    intro x
    change (D).operator.val ((D).representation (P) (J x)) =
      (D).representation (P) ((D).operator.val (J x))
    rw [greenDescendedCutoff_action,greenCanonicalOperator_fixedSection μ c hf hF,
      greenCanonicalOperator_haar,greenDescendedCutoff_action,
      greenFixedOperator_average μ c hπ hF]
  exact (c.E.denseRange_haarCanonicalRectangularVector μ).induction_on z
    (isClosed_eq ((D).operator.val.continuous.comp (greenFixedProjection μ c hf).val.continuous)
      ((greenFixedProjection μ c hf).val.continuous.comp (D).operator.val.continuous)) h

theorem greenFixedGrading_commute : Commute (D).grading (greenFixedProjection μ c hf) :=
  Subtype.ext ((D).representation_even (P))

end Bost.Criterion.Haar
