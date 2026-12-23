module

public import Bost.MeyerNest.CliffordDiracPullback
public import Bost.MeyerNest.CliffordOrdinaryPulled
public import Bost.MeyerNest.CliffordCoefficientObject
public import Bost.KK.ScalarIndex.Object

@[expose] public noncomputable section

open CategoryTheory MeasureTheory ContinuousLinearMap Bost.Analytic Bost.KK Bost.KK.ScalarIndex
open scoped ENNReal ZeroAtInfty

namespace Bost.Lafforgue.Chart

open Dirac MeyerNest

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q G : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  [IsTopologicalGroup Q] [LocallyCompactSpace Q] [Group G] [TopologicalSpace G] (C : Chart V Q)

local notation "CF" => CliffordFibre V
local notation "CS" => C₀(V,CF)
local notation "L2" => Lp (Lam V) 2 C.vol
local instance ordinaryCliffordExponent : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance ordinaryCliffordInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance ordinaryCliffordComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local instance ordinaryCliffordScalarCStar : Fact (Bost.Statement.IsCStar ℂ ℂ) :=
  ⟨Bost.Criterion.Haar.scalar_isCStar ℂ⟩

variable (q : G →* Q) (hq : Continuous q) (Γ : (CliffordFibre V))
  (hΓ : star Γ = Γ) (hΓsq : Γ*Γ = 1) (hGrade : ∀ b : (CliffordFibre V), Γ*b*Γ = cliffordGrade V b)
  (hfix : ∀ g : G, ∀ x : V, C.cliffordTransport (q g) x Γ = Γ)

local notation "X₀" => trivialCoeffObj (𝕜:=ℂ) (G:=G) ℂ
local notation "Y₀" => C.cliffordKKObject.pullback q hq
local notation "R" => C.cliffordRightGradingMultiplier Γ hΓ hΓsq hGrade q hq hfix

def cliffordOrdinaryEta : (X₀ : Obj.{0} ℂ G).Cycle Y₀ := (R).ungraded.toContinuousKasparovCycle

variable {s : ℝ} (hs : C.region s 2)

local notation "x" => C.cliffordEta.pullbackGroup q hq
local notation "y" => Analytic.GradedKasparovCycle.pullbackGroup (C.cliffordDirac hs) q hq
local notation "U" => C.cliffordLeftGradingInvolution Γ hΓ hΓsq hGrade hs q hq hfix
local notation "z" => Analytic.ContinuousKasparovCycle.pullbackGroup (C.deRhamOrdinaryPhaseCycle hs) q hq

local notation "hF" => C.pulledCliffordDirac_selfAdjoint q hq hs
local notation "hFQ" => C.pulledCliffordDirac_equivariant q hq hs
local notation "hρ" => C.pulledCliffordLeft_representation q hq Γ hΓ hΓsq hGrade hfix hs
local notation "hκ" => cliffordLeftSection_grade Γ hΓsq hGrade
local notation "L" => averagedGradingMultiplier U (cliffordLeftSection Γ) hρ hκ hF hFQ

def cliffordOrdinaryDirac : (Y₀).Cycle (X₀ : Obj.{0} ℂ G) :=
  (L).ungraded.toContinuousKasparovCycle

theorem cliffordOrdinaryProduct
    (hPos : PositiveAnticommutator (C.radialCliffordMultiplier) (C.deRhamHilbertPhase hs)) :
    KasparovCycle.IsKasparovProduct (C.cliffordOrdinaryEta q hq Γ hΓ hΓsq hGrade hfix).toKasparovCycle
      (C.cliffordOrdinaryDirac q hq Γ hΓ hΓsq hGrade hfix hs).toKasparovCycle (z).toKasparovCycle := by
  have hg := (C.cliffordProductWitnessCore hs (C.unweightedBtr_cliffordGraded_compact hs) hPos).pullbackGroup q hq
  have ht := C.pulledCliffordCreation q hq Γ hΓ hΓsq hGrade hfix hs
  have ha := averagedProductWith U (cliffordLeftSection Γ) hρ hκ hF hFQ R z C.cliffordProductCreation ht hg
  have hp := ungradedProductWith _ _ R L z C.cliffordProductCreation ht ha
  refine ⟨?_,?_,C.pulledCliffordGamma_selfAdjoint q hq hs,C.cliffordProductCreation,hp⟩
  · exact sectionMultiplierOp_star (cliffordRadial (V:=V)) continuous_cliffordRadial
      cliffordRadial_norm_le cliffordRadial_star
  · exact (L).ungraded_selfAdjoint (averagedOperator_selfAdjoint U hF)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem exists_cliffordOrdinaryFactorization :
    ∃ s : ℝ, ∃ hs : C.region s 2,
      cls (C.cliffordOrdinaryEta q hq Γ hΓ hΓsq hGrade hfix) ≫
        cls (C.cliffordOrdinaryDirac q hq Γ hΓ hΓsq hGrade hfix hs) =
        cls (X := X₀) (Y := X₀) ((C.deRhamOrdinaryPhaseCycle hs).pullbackGroup q hq) := by
  obtain ⟨s,hs,hp⟩ := C.exists_radialPhase_positive
  exact ⟨s,hs,comp_eq_of_isKasparovProduct _ _ _
    (C.cliffordOrdinaryProduct q hq Γ hΓ hΓsq hGrade hfix hs hp)⟩

end Bost.Lafforgue.Chart
