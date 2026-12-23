module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarDescendedFiberEvaluation

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped unitInterval Bost.LocallyCompact

namespace Bost.Analytic.ContinuousKasparovHomotopy

open LocallyCompact ContinuousKasparovCycle

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    {c d : ContinuousKasparovCycle α β} (h : ContinuousKasparovHomotopy c d)
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


attribute [local instance] KasparovFiberEvaluation.reducedFiberPathOrder KasparovFiberEvaluation.reducedFiberPathStarOrder
attribute [local instance] KasparovFiberEvaluation.reducedFiberSourceCStar KasparovFiberEvaluation.reducedFiberTargetCStar
local instance : SeparableSpace C(I, B) := separableSpace_pathCoefficients

local instance cstarRing_starSubalgebra {D : Type*} [NonUnitalCStarAlgebra D]
    (S : NonUnitalStarSubalgebra ℂ D) : CStarRing ↥S :=
  ⟨fun x => CStarRing.norm_mul_self_le x.val⟩

local notation "Bᵣ" => UniversalReducedHaarCrossedProduct β μ
local instance : ContinuousStar ↥(Bᵣ) := continuousStar_universalReducedHaarCrossedProduct β μ

set_option backward.isDefEq.respectTransparency false

def haarUniversalSmoothedHomotopy (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) :
    KasparovHomotopy (c.haarUniversalSmoothedOrdinaryKasparovCycle μ w hw)
      (d.haarUniversalSmoothedOrdinaryKasparovCycle μ w hw) := by
  let P := h.pathCycle
  letI : P.E.StronglyContinuous := P.continuous_module
  letI : c.E.StronglyContinuous := c.continuous_module
  letI : d.E.StronglyContinuous := d.continuous_module
  letI : NormedSpace ℝ P.E.hilbert.V := NormedSpace.restrictScalars ℝ ℂ P.E.hilbert.V
  letI : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ ℂ c.E.hilbert.V
  letI : NormedSpace ℝ d.E.hilbert.V := NormedSpace.restrictScalars ℝ ℂ d.E.hilbert.V
  letI : IsScalarTower ℝ ℂ P.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower ℝ ℂ c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower ℝ ℂ d.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let P' := P.haarSmoothedCycle μ w hw
  let c' := c.haarSmoothedCycle μ w hw
  let d' := d.haarSmoothedCycle μ w hw
  have hP : Continuous fun g : G => P'.E.translate g P'.operator :=
    P.continuous_haarSmoothedCycle_orbit μ w hw
  have hc : Continuous fun g : G => c'.E.translate g c'.operator :=
    c.continuous_haarSmoothedCycle_orbit μ w hw
  have hd : Continuous fun g : G => d'.E.translate g d'.operator :=
    d.continuous_haarSmoothedCycle_orbit μ w hw
  have e₀ : KasparovFiberEvaluation P'.toKasparovCycle 0 c'.toKasparovCycle :=
    h.start.haarSmoothedFiberEvaluation μ w hw
  have e₁ : KasparovFiberEvaluation P'.toKasparovCycle 1 d'.toKasparovCycle :=
    h.finish.haarSmoothedFiberEvaluation μ w hw
  exact ⟨KasparovFiberEvaluation.canonicalDescendedPathCycle (P := P') μ hP,
    e₀.haarDescendedFiberEvaluation μ hP hc, e₁.haarDescendedFiberEvaluation μ hP hd⟩

def haarUniversalRegularDescendedHomotopy :
    KasparovHomotopy (c.haarUniversalRegularDescendedCycle μ) (d.haarUniversalRegularDescendedCycle μ) :=
  h.haarUniversalSmoothedHomotopy μ (canonicalNormalizedWeight μ).val (canonicalNormalizedWeight μ).property

end Bost.Analytic.ContinuousKasparovHomotopy
