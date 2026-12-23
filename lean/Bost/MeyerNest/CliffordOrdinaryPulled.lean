module

public import Bost.MeyerNest.CliffordDiracPullback

@[expose] public noncomputable section

open MeasureTheory ContinuousLinearMap Bost.Analytic Bost.Lafforgue.Dirac
open scoped ENNReal ZeroAtInfty InnerProductSpace

namespace Bost.Lafforgue

local instance pulledScalarStar {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : StarRing (scalarFredholmModule (H := H)).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _

theorem star_scalarAdjointableOperator_of_selfAdjoint {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F : H →L[ℂ] H) (hF : IsSelfAdjoint F) :
    star (scalarAdjointableOperator F) = scalarAdjointableOperator F := by
  apply Subtype.ext
  change (scalarFredholmModule (H := H)).adjointVal (scalarAdjointableOperator F) = F
  exact (scalarAdjointableOperator_star F).trans hF.star_eq

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q G : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  [IsTopologicalGroup Q] [LocallyCompactSpace Q] [Group G] [TopologicalSpace G] (C : Chart V Q)

local notation "CF" => CliffordFibre V
local notation "CS" => C₀(V,CF)
local notation "L2" => Lp (Lam V) 2 C.vol
local instance pulledCliffordExponent : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance pulledCliffordInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance pulledCliffordComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

private theorem pulledDirac_left (Γ : CF) {s : ℝ} (hs : C.region s 2) (f : CS) (u : L2) :
    (C.cliffordDirac hs).representation (cliffordLeftSection Γ f) u =
      C.cliffordHilbertMultiplier Γ ((C.cliffordDirac hs).representation f u) :=
  (DFunLike.congr_fun (C.cliffordDirac_representation hs (cliffordLeftSection Γ f)) u).trans
    ((C.cliffordHilbertMultiplier_left Γ f u).trans
      (congrArg (C.cliffordHilbertMultiplier Γ)
        (DFunLike.congr_fun (C.cliffordDirac_representation hs f) u).symm))

theorem pulledCliffordLeft_representation (q : G →* Q) (hq : Continuous q) (Γ : CF)
    (hΓ : star Γ = Γ) (hΓsq : Γ*Γ = 1) (hGrade : ∀ b : CF, Γ*b*Γ = cliffordGrade V b)
    (hfix : ∀ g : G, ∀ x : V, C.cliffordTransport (q g) x Γ = Γ)
    {s : ℝ} (hs : C.region s 2) (f : CS) :
    (Analytic.GradedKasparovCycle.pullbackGroup (C.cliffordDirac hs) q hq).representation
        (cliffordLeftSection Γ f) =
      (C.cliffordLeftGradingInvolution Γ hΓ hΓsq hGrade hs q hq hfix).adjointable.val *
        (Analytic.GradedKasparovCycle.pullbackGroup (C.cliffordDirac hs) q hq).representation f :=
  ContinuousLinearMap.ext fun u => C.pulledDirac_left Γ hs f u

omit [IsTopologicalGroup Q] [LocallyCompactSpace Q] in
private theorem pulledProductCreation_apply (f : CS) (u : L2) :
    C.cliffordProductCreation f u = C.cliffordMultiply f u := rfl

theorem pulledCliffordCreation (q : G →* Q) (hq : Continuous q) (Γ : CF)
    (hΓ : star Γ = Γ) (hΓsq : Γ*Γ = 1) (hGrade : ∀ b : CF, Γ*b*Γ = cliffordGrade V b)
    (hfix : ∀ g : G, ∀ x : V, C.cliffordTransport (q g) x Γ = Γ)
    {s : ℝ} (hs : C.region s 2) (f : CS) (u : L2) :
    C.cliffordProductCreation
        ((C.cliffordRightGradingMultiplier Γ hΓ hΓsq hGrade q hq hfix).map f) u =
      C.cliffordProductCreation f
        ((C.cliffordLeftGradingInvolution Γ hΓ hΓsq hGrade hs q hq hfix).map u) := by
  have hR : (C.cliffordRightGradingMultiplier Γ hΓ hΓsq hGrade q hq hfix).map f =
      cliffordRightSectionIsometry Γ hΓ hΓsq f := by
    delta cliffordRightGradingMultiplier sectionCycleRightGrading multiplierCycleRightGrading
    rfl
  have hU : (C.cliffordLeftGradingInvolution Γ hΓ hΓsq hGrade hs q hq hfix).map u =
      C.cliffordHilbertMultiplier Γ u := rfl
  rw [hR, hU, C.pulledProductCreation_apply, C.pulledProductCreation_apply]
  exact C.cliffordHilbertMultiplier_right Γ hΓ hΓsq f u

omit [LocallyCompactSpace Q] in
theorem pulledCliffordGamma_selfAdjoint (q : G →* Q) (hq : Continuous q)
    {s : ℝ} (hs : C.region s 2) :
    star (Analytic.ContinuousKasparovCycle.pullbackGroup (C.deRhamOrdinaryPhaseCycle hs) q hq).operator =
      (Analytic.ContinuousKasparovCycle.pullbackGroup (C.deRhamOrdinaryPhaseCycle hs) q hq).operator :=
  star_scalarAdjointableOperator_of_selfAdjoint (C.deRhamHilbertPhase hs)
    (C.deRhamHilbertPhase_selfAdjoint hs)

end Chart

end Bost.Lafforgue
