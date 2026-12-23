module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarKasparovCycleDescent
public import Bost.LocallyCompact.HaarLinkingCanonicalCoefficients

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact

local instance cstarRing_starSubalgebra {D : Type*} [NonUnitalCStarAlgebra D]
    (S : NonUnitalStarSubalgebra ℂ D) : CStarRing ↥S where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

def relabelOrdinaryCycle {DL DR DA DB : Type*}
    [NonUnitalCStarAlgebra DL] [NonUnitalCStarAlgebra DR] [NonUnitalCStarAlgebra DA] [NonUnitalCStarAlgebra DB]
    (L : NonUnitalStarSubalgebra ℂ DL) (R : NonUnitalStarSubalgebra ℂ DR)
    (A : NonUnitalStarSubalgebra ℂ DA) (B : NonUnitalStarSubalgebra ℂ DB)
    (hL : IsClosed (L : Set DL)) (hA : IsClosed (A : Set DA))
    (d : KasparovCycle (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := ↥L))
      (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := ↥R)))
    (φ : ↥A →⋆ₙₐ[ℂ] ↥L) (e : IsometricStarAlgebraEquiv ℂ ↥R ↥B) :
    KasparovCycle (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := ↥A))
      (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := ↥B)) :=
  letI : IsClosed (L : Set DL) := hL
  letI : IsClosed (A : Set DA) := hA
  letI : NonUnitalCStarAlgebra ↥L := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra L
  letI : NonUnitalCStarAlgebra ↥A := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra A
  let d' := d.pullback (δ := IsometricAction.trivial) φ (NonUnitalStarAlgHom.norm_apply_le φ) (fun _ _ => rfl)
  d'.changeCoefficients e (fun _ _ => rfl)

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


local notation "E" => c.E
local notation "Y" => c.E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "λ₁" => c.E.linkingModule.normContinuousEndomorphismAction
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "P" => haarRegularCovariant λ₁ μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ)
  (NonUnitalStarAlgHom.norm_apply_le ρ)
local notation "ρA" => NonUnitalStarAlgHom.comp (ρ) (KasparovCycle.haarLeftLinkingCoefficient c.toKasparovCycle)
local notation "q" => CovariantRepresentation.representation (P) c.E.linkingSecondMultiplier
local notation "H₀" => HaarL2 (H := faithfulCoefficientHilbert Y) μ


def haarUniversalOrdinaryKasparovCycle [SeparableSpace B]
    (hF : Continuous fun g : G => c.E.translate g c.operator) :=
  let S := (E).reducedCompactLinkingAlgebra μ
  let L := reducedHaarStarSubalgebra α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρA))
    (NonUnitalStarAlgHom.norm_apply_le (ρA)) (map_star (ρA))
  let R := restrictedCoefficientCorner (q) ((E).regularLinkingSecondProjection_star μ) S
  let Aᵣ := UniversalReducedHaarCrossedProduct α μ
  let Bᵣ := UniversalReducedHaarCrossedProduct β μ
  let φ := haarReducedRegularComparison α μ (faithfulCoefficientRepresentation A) (ρA)
    (faithfulCoefficientRepresentation_injective A)
  relabelOrdinaryCycle L R Aᵣ Bᵣ isClosed_closure isClosed_closure
    (c.haarOrdinaryKasparovCycle μ hF) φ ((E).haarReducedRightCoefficientEquiv μ)

omit [c.E.StronglyContinuous] [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] in
def universalDescendNormContinuousCycle [SeparableSpace B]
    (hOrbit : Continuous fun g : G => c.E.translate g c.operator) :=
  letI : c.E.StronglyContinuous := c.continuous_module
  letI : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ ℂ c.E.hilbert.V
  letI : IsScalarTower ℝ ℂ c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  c.haarUniversalOrdinaryKasparovCycle μ hOrbit

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] [α.PreservesStar]
    [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous] [μ.InnerRegular] [SFinite μ] in
theorem universalSmoothedCycle_orbit (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) :
    let d := c.haarSmoothedCycle μ w hw
    Continuous fun g : G => d.E.translate g d.operator :=
  c.continuous_haarSmoothedCycle_orbit μ w hw

def haarUniversalSmoothedOrdinaryKasparovCycle [SeparableSpace B]
    (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) :=
  universalDescendNormContinuousCycle (c.haarSmoothedCycle μ w hw) μ (universalSmoothedCycle_orbit c μ w hw)

opaque canonicalNormalizedWeight : {w : Lp ℝ 1 μ // (∫ g, w g ∂μ) = 1} :=
  Classical.indefiniteDescription _ (LocallyCompact.exists_haarAveragingWeight μ)

def haarUniversalRegularDescendedCycle [SeparableSpace B] :=
  c.haarUniversalSmoothedOrdinaryKasparovCycle μ (canonicalNormalizedWeight μ).val
    (canonicalNormalizedWeight μ).property

end Bost.Analytic.ContinuousKasparovCycle
