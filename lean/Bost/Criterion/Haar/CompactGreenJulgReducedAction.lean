module

public import Bost.Criterion.Haar.CompactGreenJulgCutoffAction
public import Bost.LocallyCompact.HaarKasparovCanonicalDescent
public import Bost.LocallyCompact.HaarCanonicalLinkingModule
public import OAI.Analysis.WeakInfiniteness.TensorFoundations
public import Bost.Analytic.DenseHilbertModuleEquivalence
public import Bost.Analytic.EquivariantHilbertModuleProjection

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]
  (E : EquivariantHilbertModule β) [E.StronglyContinuous]

local instance greenReducedModuleReal : NormedSpace ℝ E.hilbert.V :=
  NormedSpace.restrictScalars ℝ ℂ E.hilbert.V
local instance greenReducedModuleTower : IsScalarTower ℝ ℂ E.hilbert.V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local notation "M" => E.haarCanonicalRectangularModule μ
local notation "J" => E.haarCanonicalRectangularVector μ

def greenDescendedFixedSection (x : E.hilbert.V) : (M).V :=
  J (greenFixedL1Vector β μ E x)

theorem greenDescendedFixedSection_inner (x y : E.hilbert.V) :
    (M).inner (greenDescendedFixedSection μ E x) (greenDescendedFixedSection μ E y) =
      universalRegularHaarComparison β μ (compactHaarClass β μ (greenFixedCoefficient β E x y)) := by
  exact (E.haarCanonicalRectangularVector_inner μ (greenFixedL1Vector β μ E x)
    (greenFixedL1Vector β μ E y)).trans
      (congrArg (universalRegularHaarComparison β μ) (greenFixedL1Vector_pairing β μ E x y))

theorem greenDescendedFixedSection_right (x : E.hilbert.V) (b : C(G,B)) :
    (M).right (universalRegularHaarComparison β μ (compactHaarClass β μ (greenCrossedVector β b)))
      (greenDescendedFixedSection μ E x) =
        greenDescendedFixedSection μ E (greenTensorValue β E μ x b) := by
  exact (E.haarCanonicalRectangularVector_right μ (greenFixedL1Vector β μ E x)
    (compactHaarClass β μ (greenCrossedVector β b))).trans
      (congrArg J (greenFixedL1Vector_right β μ E x b))

section Cutoff

variable [SeparableSpace B]
  (c : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β)
  [c.E.StronglyContinuous] (hf : Continuous fun g : G => c.E.translate g c.operator)

local notation "τ" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local instance greenReducedModuleTrivial : (τ).StronglyContinuous := ⟨fun _ => continuous_const⟩
local instance greenReducedModuleTrivialStar : (τ).PreservesStar := ⟨fun _ _ => rfl⟩
local instance greenReducedScalarOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder _
local instance greenReducedScalarStarOrder : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing _
local instance greenReducedCutoffRegular : μ.Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ

local instance greenReducedCutoffReal : NormedSpace ℝ c.E.hilbert.V :=
  NormedSpace.restrictScalars ℝ ℂ c.E.hilbert.V
local instance greenReducedCutoffTower : IsScalarTower ℝ ℂ c.E.hilbert.V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local notation "D" => c.haarUniversalOrdinaryKasparovCycle μ hf
local notation "Jc" => c.E.haarCanonicalRectangularVector μ
local instance greenReducedCrossedCStar : NonUnitalCStarAlgebra ↥(UniversalReducedHaarCrossedProduct β μ) :=
  universalReducedHaarCStarAlgebra β μ
local instance greenReducedCrossedOrder : PartialOrder ↥(UniversalReducedHaarCrossedProduct β μ) :=
  CStarAlgebra.spectralOrder _
local instance greenReducedCrossedStarOrder : StarOrderedRing ↥(UniversalReducedHaarCrossedProduct β μ) :=
  CStarAlgebra.spectralOrderedRing _

def greenDescendedCutoff :=
  universalRegularHaarComparison τ μ (greenHaarScalarCutoff (G := G) μ)

theorem greenDescendedCutoff_idempotent :
    greenDescendedCutoff (G := G) μ * greenDescendedCutoff μ = greenDescendedCutoff μ := by
  unfold greenDescendedCutoff
  rw [← map_mul,greenHaarScalarCutoff_idempotent]

theorem greenDescendedCutoff_star :
    star (greenDescendedCutoff (G := G) μ) = greenDescendedCutoff μ := by
  unfold greenDescendedCutoff
  rw [← map_star,greenHaarScalarCutoff_star]

theorem greenDescendedCutoff_action (x : Lp c.E.hilbert.V 1 μ) :
    (D).representation (greenDescendedCutoff (G := G) μ) (Jc x) =
      greenDescendedFixedSection μ c.E (greenCutoffAverage μ c x) := by
  let f := greenHaarScalarCutoff (G := G) μ
  let Y := c.E.linkingModule.NormContinuousEndomorphismAlgebra
  let ρ := faithfulCoefficientRepresentation Y
  let ρA := NonUnitalStarAlgHom.comp ρ c.toKasparovCycle.haarLeftLinkingCoefficient
  let σ := faithfulCoefficientRepresentation ℂ
  let C := haarReducedRegularComparison τ μ σ ρA (faithfulCoefficientRepresentation_injective ℂ)
  let a := universalRegularHaarComparison τ μ f
  let T := c.E.haarCompactLinkingRectangularVector μ x
  have hVec (z : Lp c.E.hilbert.V 1 μ) : Jc z = c.E.haarCompactLinkingRectangularVector μ z :=
    c.E.haarCompactLinkingRectangularVectorCLM_apply μ z
  have h : (D).representation a (Jc x) = Jc (c.haarL1Left μ f x) := by
    refine (congrArg ((D).representation a) (hVec x)).trans (Eq.trans ?_ (hVec _).symm)
    apply Subtype.ext
    change ((C a).val * T.val : HaarL2 (H := faithfulCoefficientHilbert Y) μ →L[ℂ] _) =
      (c.E.haarCompactLinkingRectangularVector μ (c.haarL1Left μ f x)).val
    have hC := haarReducedRegularComparison_apply τ μ σ ρA (faithfulCoefficientRepresentation_injective ℂ) f
    have hf' := regularIntegrated_mapCoefficients μ c.toKasparovCycle.haarLeftLinkingCoefficient
      c.toKasparovCycle.haarLeftLinkingCoefficient_equivariant ρ f
    exact (congrArg (fun b => b.val * T.val) hC).trans
      ((congrArg (fun b => b * T.val) hf').trans (c.haarRegularLeft_integratedValue μ f x))
  exact h.trans (congrArg Jc (greenCutoffL1Left μ c x))

end Cutoff

end Bost.Criterion.Haar
