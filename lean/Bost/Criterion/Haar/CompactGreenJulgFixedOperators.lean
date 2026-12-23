module

public import Bost.Criterion.Haar.CompactGreenJulgFixedRange
public import Bost.Criterion.Haar.CompactGreenJulgAveraging

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [SeparableSpace B] {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]
  (c : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β)
  [c.E.StronglyContinuous] (hf : Continuous fun g : G => c.E.translate g c.operator)

local notation "τ" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local instance greenFixedOperatorTrivialContinuous : (τ).StronglyContinuous := ⟨fun _ => continuous_const⟩
local instance greenFixedOperatorTrivialStar : (τ).PreservesStar := ⟨fun _ _ => rfl⟩
local instance greenFixedOperatorScalarOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder _
local instance greenFixedOperatorScalarStarOrder : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing _
local instance greenFixedOperatorRegular : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
local instance greenFixedOperatorReal : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ ℂ c.E.hilbert.V
local instance greenFixedOperatorTower : IsScalarTower ℝ ℂ c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local notation "R" => (UniversalReducedHaarCrossedProduct β μ)
local instance greenFixedOperatorReducedCStar : NonUnitalCStarAlgebra ↥R := universalReducedHaarCStarAlgebra β μ

local notation "E" => c.E
local notation "J" => c.E.haarCanonicalRectangularVector μ
local notation "M" => c.E.haarCanonicalRectangularModule μ
local notation "D" => c.haarUniversalOrdinaryKasparovCycle μ hf
local notation "Q" => greenFixedModule μ c.E

omit [SeparableSpace B] [IsProbabilityMeasure μ] in
private theorem greenCanonicalVector_eq (x : Lp (E).hilbert.V 1 μ) :
    J x = (E).haarCompactLinkingRectangularVector μ x :=
  (E).haarCompactLinkingRectangularVectorCLM_apply μ x

omit [IsProbabilityMeasure μ] in
theorem greenCanonicalOperator_haar (x : Lp (E).hilbert.V 1 μ) :
    (D).operator.val (J x) = J (c.operator.val.compLpL 1 μ x) := by
  refine (congrArg (D).operator.val (greenCanonicalVector_eq μ c x)).trans
    (Eq.trans ?_ (greenCanonicalVector_eq μ c _).symm)
  apply Subtype.ext
  exact (E).haarDescendAdjointable_integratedValue μ c.operator hf x

omit [IsProbabilityMeasure μ] in
theorem greenCanonicalGrading_haar (x : Lp (E).hilbert.V 1 μ) :
    (D).grading.val (J x) = J (c.grading.val.compLpL 1 μ x) := by
  refine (congrArg (D).grading.val (greenCanonicalVector_eq μ c x)).trans
    (Eq.trans ?_ (greenCanonicalVector_eq μ c _).symm)
  apply Subtype.ext
  exact (E).haarDescendAdjointable_integratedValue μ c.grading
    ((E).mem_normContinuousEndomorphisms_of_fixed c.grading_equivariant) x

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [PartialOrder B] [StarOrderedRing B]
  [SeparableSpace B] [β.StronglyContinuous] [β.PreservesStar] [μ.IsHaarMeasure] [μ.InnerRegular] in
private theorem greenFixedL1Vector_operator (T : (E).hilbert.adjointable)
    (hT : ∀ g, (E).translate g T=T) (x : (E).hilbert.V) :
    T.val.compLpL 1 μ (greenFixedL1Vector β μ E x) = greenFixedL1Vector β μ E (T.val x) := by
  apply Lp.ext
  have hcomm (g : G) : T.val ((E).act g x) = (E).act g (T.val x) := by
    have h := congrArg (fun S : (E).hilbert.adjointable => S.val ((E).act g x)) (hT g)
    change (E).act g (T.val ((E).act g⁻¹ ((E).act g x))) = T.val ((E).act g x) at h
    rw [← (E).act_mul,inv_mul_cancel,(E).act_one] at h
    exact h.symm
  filter_upwards [T.val.coeFn_compLpL (greenFixedL1Vector β μ E x),greenFixedL1Vector_ae β μ E x,
    greenFixedL1Vector_ae β μ E (T.val x)] with g hg hx hy
  exact (hg.trans (congrArg T.val hx)).trans ((hcomm g).trans hy.symm)

theorem greenCanonicalOperator_fixedSection (hF : ∀ g, (E).translate g c.operator=c.operator)
    (x : (E).hilbert.V) :
    (D).operator.val (greenDescendedFixedSection μ E x) = greenDescendedFixedSection μ E (c.operator.val x) := by
  exact (greenCanonicalOperator_haar μ c hf (greenFixedL1Vector β μ E x)).trans
    (congrArg J (greenFixedL1Vector_operator μ c c.operator hF x))

theorem greenCanonicalGrading_fixedSection (x : (E).hilbert.V) :
    (D).grading.val (greenDescendedFixedSection μ E x) = greenDescendedFixedSection μ E (c.grading.val x) := by
  exact (greenCanonicalGrading_haar μ c hf (greenFixedL1Vector β μ E x)).trans
    (congrArg J (greenFixedL1Vector_operator μ c c.grading c.grading_equivariant x))

end Bost.Criterion.Haar
