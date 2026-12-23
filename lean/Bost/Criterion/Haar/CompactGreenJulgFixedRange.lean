module

public import Bost.Criterion.Haar.CompactGreenJulgFixedModule

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]
  (E : EquivariantHilbertModule β) [E.StronglyContinuous]

private theorem closedRange_eq_range_of_dense_factor {V W X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (J : X →L[ℂ] V) (hJ : DenseRange J) (L : W →ₗ[ℂ] V) (T : V →L[ℂ] V)
    (f : X → W) (hf : ∀ x, T (J x) = L (f x)) (ht : ∀ y, T (L y)=L y) :
    ((LinearMap.range L).topologicalClosure : Set V) = range T := by
  apply Set.Subset.antisymm
  · have hclosed : IsClosed {v : V | T v=v} := isClosed_eq T.continuous continuous_id
    have hs : (LinearMap.range L : Set V) ⊆ {v : V | T v=v} := by
      rintro _ ⟨v,rfl⟩
      exact ht v
    intro v hv
    have h := closure_minimal hs hclosed hv
    exact ⟨v,h⟩
  · rintro _ ⟨x,rfl⟩
    have hclosed : IsClosed ((LinearMap.range L).topologicalClosure : Set V) := Submodule.isClosed_topologicalClosure _
    have hm : range J ⊆ T ⁻¹' ((LinearMap.range L).topologicalClosure : Set V) := by
      rintro _ ⟨y,rfl⟩
      change T (J y) ∈ (LinearMap.range L).topologicalClosure
      rw [hf]
      exact Submodule.le_topologicalClosure _ ⟨f y,rfl⟩
    exact closure_minimal hm (hclosed.preimage T.continuous) (hJ x)

section Cutoff

variable [SeparableSpace B]
  (c : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β)
  [c.E.StronglyContinuous] (hf : Continuous fun g : G => c.E.translate g c.operator)
  (hπ : c.representation (1:ℂ)=1)

local instance greenFixedSpanTrivialContinuous : (IsometricAction.trivial : IsometricAction ℂ G ℂ).StronglyContinuous :=
  ⟨fun _ => continuous_const⟩
local instance greenFixedSpanTrivialStar : (IsometricAction.trivial : IsometricAction ℂ G ℂ).PreservesStar := ⟨fun _ _ => rfl⟩
local instance greenFixedSpanScalarOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder _
local instance greenFixedSpanScalarStarOrder : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing _
local instance greenFixedSpanRegular : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
local instance greenFixedSpanReal : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ ℂ c.E.hilbert.V
local instance greenFixedSpanTower : IsScalarTower ℝ ℂ c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local instance greenFixedRangeReducedCStar : NonUnitalCStarAlgebra ↥(UniversalReducedHaarCrossedProduct β μ) :=
  universalReducedHaarCStarAlgebra β μ
local notation "D" => c.haarUniversalOrdinaryKasparovCycle μ hf

include hπ in
theorem greenFixedSpan_eq_cutoff_range :
    (greenFixedSpan μ c.E : Set (c.E.haarCanonicalRectangularModule μ).V) =
      range ((D).representation (greenDescendedCutoff (G := G) μ)) := by
  let T : (c.E.haarCanonicalRectangularModule μ).V →L[ℂ] (c.E.haarCanonicalRectangularModule μ).V :=
    (D).representation (greenDescendedCutoff (G := G) μ)
  let J := c.E.haarCanonicalRectangularVector μ
  let L := greenFixedSectionLinear μ c.E
  have hMap (x : Lp c.E.hilbert.V 1 μ) : T (J x)=L (greenCutoffAverage μ c x) :=
    greenDescendedCutoff_action μ c hf x
  have hFix (v : c.E.hilbert.V) : T (L v)=L v := by
    change T (J (greenFixedL1Vector β μ c.E v)) = L v
    exact (hMap (greenFixedL1Vector β μ c.E v)).trans
      (congrArg L ((greenCutoffAverage_fixedSection μ c v).trans (DFunLike.congr_fun hπ v)))
  exact closedRange_eq_range_of_dense_factor J (c.E.denseRange_haarCanonicalRectangularVector μ)
    L T (greenCutoffAverage μ c) hMap hFix

end Cutoff

end Bost.Criterion.Haar
