module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarKasparovCanonicalDescent
public import Bost.LocallyCompact.HaarCanonicalLinkingModule
public import Bost.LocallyCompact.HaarKasparovLinkingLeft
public import Bost.LocallyCompact.HaarCanonicalAdjointable

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap TopologicalSpace

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact EquivariantHilbertModule

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] [SeparableSpace B]
    (hF : Continuous fun g : G => c.E.translate g c.operator)

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


attribute [local instance] cstarRing_starSubalgebra

local notation "E" => c.E
local notation "Y" => c.E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "λ₁" => c.E.linkingModule.normContinuousEndomorphismAction
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "P" => regularHaarRepresentation λ₁ μ (ρ)
local notation "ρA" => NonUnitalStarAlgHom.comp (ρ) (KasparovCycle.haarLeftLinkingCoefficient c.toKasparovCycle)
local notation "J" => EquivariantHilbertModule.haarCanonicalRectangularVector c.E μ
local notation "D" => c.haarUniversalOrdinaryKasparovCycle μ hF

set_option backward.isDefEq.respectTransparency false

theorem haarUniversalOrdinaryKasparovCycle_hilbert_eq :
    (D).E.hilbert = (E).haarCanonicalRectangularModule μ := rfl

omit [PartialOrder A] [StarOrderedRing A] [α.PreservesStar] [α.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] [SeparableSpace B] in
private theorem canonicalVector_eq (x : Lp (E).hilbert.V 1 μ) :
    (J) x = (E).haarCompactLinkingRectangularVector μ x :=
  (E).haarCompactLinkingRectangularVectorCLM_apply μ x

theorem haarUniversalOrdinaryKasparovCycle_operator_haar (x : Lp (E).hilbert.V 1 μ) :
    (D).operator.val ((J) x) = (J) (c.operator.val.compLpL 1 μ x) := by
  refine (congrArg (D).operator.val (c.canonicalVector_eq μ x)).trans (Eq.trans ?_ (c.canonicalVector_eq μ _).symm)
  apply Subtype.ext
  exact (E).haarDescendAdjointable_integratedValue μ c.operator hF x

theorem haarUniversalOrdinaryKasparovCycle_grading_haar (x : Lp (E).hilbert.V 1 μ) :
    (D).grading.val ((J) x) = (J) (c.grading.val.compLpL 1 μ x) := by
  refine (congrArg (D).grading.val (c.canonicalVector_eq μ x)).trans (Eq.trans ?_ (c.canonicalVector_eq μ _).symm)
  apply Subtype.ext
  exact (E).haarDescendAdjointable_integratedValue μ c.grading
    ((E).mem_normContinuousEndomorphisms_of_fixed c.grading_equivariant) x

theorem haarUniversalOrdinaryKasparovCycle_operator_eq :
    (D).operator = (E).haarCanonicalDescendedAdjointable μ c.operator hF := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  refine ((E).denseRange_haarCanonicalRectangularVector μ).induction_on x
    (isClosed_eq (D).operator.val.continuous ((E).haarCanonicalDescendedAdjointable μ c.operator hF).val.continuous) ?_
  intro v
  exact (c.haarUniversalOrdinaryKasparovCycle_operator_haar μ hF v).trans
    ((E).haarCanonicalDescendedAdjointable_apply_haar μ c.operator hF v).symm

theorem haarUniversalOrdinaryKasparovCycle_grading_eq :
    (D).grading = (E).haarCanonicalDescendedAdjointable μ c.grading
      ((E).mem_normContinuousEndomorphisms_of_fixed c.grading_equivariant) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  refine ((E).denseRange_haarCanonicalRectangularVector μ).induction_on x
    (isClosed_eq (D).grading.val.continuous ((E).haarCanonicalDescendedAdjointable μ c.grading
      ((E).mem_normContinuousEndomorphisms_of_fixed c.grading_equivariant)).val.continuous) ?_
  intro v
  exact (c.haarUniversalOrdinaryKasparovCycle_grading_haar μ hF v).trans
    ((E).haarCanonicalDescendedAdjointable_apply_haar μ c.grading
      ((E).mem_normContinuousEndomorphisms_of_fixed c.grading_equivariant) v).symm

theorem haarUniversalOrdinaryKasparovCycle_representation_haar
    (f : HaarCrossedProduct α μ) (x : Lp (E).hilbert.V 1 μ) :
    (D).representation (universalRegularHaarComparison α μ f) ((J) x) = (J) (c.haarL1Left μ f x) := by
  let σ := faithfulCoefficientRepresentation A
  let C := haarReducedRegularComparison α μ σ (ρA) (faithfulCoefficientRepresentation_injective A)
  let a := universalRegularHaarComparison α μ f
  let T := (E).haarCompactLinkingRectangularVector μ x
  refine (congrArg ((D).representation a) (c.canonicalVector_eq μ x)).trans
    (Eq.trans ?_ (c.canonicalVector_eq μ _).symm)
  apply Subtype.ext
  change ((C a).val * T.val : HaarL2 (H := faithfulCoefficientHilbert Y) μ →L[ℂ] _) =
    ((E).haarCompactLinkingRectangularVector μ (c.haarL1Left μ f x)).val
  have hC := haarReducedRegularComparison_apply α μ σ (ρA) (faithfulCoefficientRepresentation_injective A) f
  have hf := regularIntegrated_mapCoefficients μ c.toKasparovCycle.haarLeftLinkingCoefficient
    c.toKasparovCycle.haarLeftLinkingCoefficient_equivariant (ρ) f
  exact (congrArg (fun b => b.val * T.val) hC).trans
    ((congrArg (fun b => b * T.val) hf).trans (c.haarRegularLeft_integratedValue μ f x))

end Bost.Analytic.ContinuousKasparovCycle
