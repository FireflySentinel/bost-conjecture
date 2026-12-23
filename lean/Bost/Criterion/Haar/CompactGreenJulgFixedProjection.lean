module

public import Bost.Criterion.Haar.CompactGreenJulgFixedProjectionBase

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
local instance greenFixedProjectionTrivialContinuous : (τ).StronglyContinuous := ⟨fun _ => continuous_const⟩
local instance greenFixedProjectionTrivialStar : (τ).PreservesStar := ⟨fun _ _ => rfl⟩
local instance greenFixedProjectionScalarOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder _
local instance greenFixedProjectionScalarStarOrder : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing _
local instance greenFixedProjectionRegular : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
local instance greenFixedProjectionReal : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ ℂ c.E.hilbert.V
local instance greenFixedProjectionTower : IsScalarTower ℝ ℂ c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local notation "R" => (UniversalReducedHaarCrossedProduct β μ)

local notation "E" => c.E
local notation "J" => c.E.haarCanonicalRectangularVector μ
local notation "M" => c.E.haarCanonicalRectangularModule μ
local notation "D" => greenDescendedCycle μ c hf
local notation "Q" => greenFixedModule μ c.E
local notation "P" => greenDescendedCutoff (G := G) μ

local notation "R₀" => UniversalReducedHaarCrossedProduct τ μ
local instance greenCutoffCrossedOrder : PartialOrder ↥R₀ := CStarAlgebra.spectralOrder _
local instance greenCutoffCrossedStarOrder : StarOrderedRing ↥R₀ := CStarAlgebra.spectralOrderedRing _

def greenCutoffHom : ℂ →⋆ₙₐ[ℂ] ↥R₀ where
  toFun a := a • (P)
  map_zero' := zero_smul _ _
  map_add' a b := add_smul a b _
  map_mul' a b := by rw [smul_mul_smul_comm,greenDescendedCutoff_idempotent]
  map_smul' a b := (smul_smul a b _).symm
  map_star' a := by rw [star_smul,greenDescendedCutoff_star]

theorem greenCutoffHom_norm (a : ℂ) : ‖greenCutoffHom μ a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le _ _

def greenCutoffPulledCycle :
    KasparovCycle (IsometricAction.trivial : IsometricAction ℂ PUnit.{1} ℂ)
      (IsometricAction.trivial : IsometricAction ℂ PUnit.{1} ↥R) :=
  (D).pullback (greenCutoffHom μ) (greenCutoffHom_norm μ) (fun _ _ => rfl)

theorem greenCutoffPulledCycle_projection :
    scalarCycleProjection (greenCutoffPulledCycle μ c hf) = greenFixedProjection μ c hf := by
  apply Subtype.ext
  change (D).representation (greenCutoffHom μ 1) = _
  rw [show greenCutoffHom μ 1=greenDescendedCutoff μ from one_smul ℂ _]
  rfl

include hπ in
theorem greenCutoffPulledCycle_range :
    (greenFixedSpan μ c.E : Set (M).V) = range (scalarCycleProjection (greenCutoffPulledCycle μ c hf)).val := by
  rw [greenCutoffPulledCycle_projection]
  exact greenFixedProjection_range μ c hf hπ

include hπ in
def greenFixedCycle (hF : ∀ g, c.E.translate g c.operator=c.operator) :
    ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ PUnit.{1} ℂ)
      (IsometricAction.trivial : IsometricAction ℂ PUnit.{1} ↥R) :=
  ordinaryContinuous (scalarRestrictedCycle (greenCutoffPulledCycle μ c hf)
    (greenFixedSpan μ c.E) (greenFixedSpan_closed μ c.E) (greenFixedSpan_right μ c.E)
    (greenCutoffPulledCycle_range μ c hf hπ)
    (by
      rw [greenCutoffPulledCycle_projection]
      exact greenFixedOperator_commute μ c hf hπ hF))

include hπ in
theorem greenFixedCycle_representation_one (hF : ∀ g, c.E.translate g c.operator=c.operator) :
    (greenFixedCycle μ c hf hπ hF).representation 1 = 1 := by
  change (1:ℂ) • (1 : (Q).V →L[ℂ] (Q).V) = _
  exact one_smul _ _

include hπ in
theorem greenFixedCycle_grading (hF : ∀ g, c.E.translate g c.operator=c.operator)
    (x : c.E.hilbert.V) :
    (greenFixedCycle μ c hf hπ hF).grading.val (greenFixedVector μ c.E x) =
      greenFixedVector μ c.E (c.grading.val x) := by
  apply Subtype.ext
  exact greenCanonicalGrading_fixedSection μ c hf x

include hπ in
theorem greenFixedCycle_operator (hF : ∀ g, c.E.translate g c.operator=c.operator)
    (x : c.E.hilbert.V) :
    (greenFixedCycle μ c hf hπ hF).operator.val (greenFixedVector μ c.E x) =
      greenFixedVector μ c.E (c.operator.val x) := by
  apply Subtype.ext
  exact greenCanonicalOperator_fixedSection μ c hf hF x



include hπ in
theorem greenFixedCycle_operator_star (hF : ∀ g, c.E.translate g c.operator=c.operator)
    (hS : star c.operator=c.operator) :
    star (greenFixedCycle μ c hf hπ hF).operator=(greenFixedCycle μ c hf hπ hF).operator := by
  let d := greenFixedCycle μ c hf hπ hF
  let L := d.operator.val
  apply Subtype.ext
  apply ((Q).isAdjoint_star d.operator).unique
  intro u v
  refine (greenFixedVector_dense μ c.E).induction_on₂
    (isClosed_eq ((Q).continuous_pairing.comp ((L.continuous.comp continuous_fst).prodMk continuous_snd))
      ((Q).continuous_pairing.comp (continuous_fst.prodMk (L.continuous.comp continuous_snd)))) (fun x y => ?_) u v
  change (Q).inner (L (greenFixedVector μ c.E x)) (greenFixedVector μ c.E y) =
    (Q).inner (greenFixedVector μ c.E x) (L (greenFixedVector μ c.E y))
  change (Q).inner ((greenFixedCycle μ c hf hπ hF).operator.val (greenFixedVector μ c.E x)) (greenFixedVector μ c.E y) =
    (Q).inner (greenFixedVector μ c.E x) ((greenFixedCycle μ c hf hπ hF).operator.val (greenFixedVector μ c.E y))
  rw [greenFixedCycle_operator,greenFixedCycle_operator,greenFixedVector_inner,greenFixedVector_inner]
  apply congrArg (fun f => universalRegularHaarComparison β μ (compactHaarClass β μ f))
  apply ContinuousMap.ext
  intro g
  change c.E.hilbert.inner (c.operator.val x) (c.E.act g y) =
    c.E.hilbert.inner x (c.E.act g (c.operator.val y))
  rw [c.E.hilbert.isAdjoint_star c.operator,hS]
  apply congrArg (c.E.hilbert.inner x)
  have h := congrArg (fun T : c.E.hilbert.adjointable => T.val (c.E.act g y)) (hF g)
  change c.E.act g (c.operator.val (c.E.act g⁻¹ (c.E.act g y))) = c.operator.val (c.E.act g y) at h
  rw [← c.E.act_mul,inv_mul_cancel,c.E.act_one] at h
  exact h.symm


end Bost.Criterion.Haar
