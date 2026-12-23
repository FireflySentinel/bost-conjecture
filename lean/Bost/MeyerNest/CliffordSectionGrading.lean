module

public import Bost.Almost.CliffordEta
public import Bost.MeyerNest.CliffordRightMultiplier

@[expose] public noncomputable section

open Bost.Analytic Bost.Lafforgue.Dirac ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q G : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
  (C : Chart V Q)

local notation "CF" => CliffordFibre V
local notation "CS" => C₀(V,CF)
local instance scalarCliffordSectionFibre : CStarAlgebra CF := cliffordFibreCStar V

variable (Γ : (CliffordFibre V)) (hΓ : star Γ = Γ) (hΓsq : Γ*Γ = 1)
  (hGrade : ∀ b : (CliffordFibre V), Γ*b*Γ = cliffordGrade V b)

omit [MeasurableSpace V] [BorelSpace V] in
include hΓsq hGrade in
theorem cliffordGrade_parityUnitary : cliffordGrade V Γ = Γ := by
  rw [← hGrade Γ,hΓsq,one_mul]

def cliffordRightSectionIsometry : CS →ₗᵢ[ℂ] CS :=
  unitaryRightSectionIsometry Γ hΓ hΓsq

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordRightSectionIsometry_apply (f : CS) (x : V) :
    cliffordRightSectionIsometry Γ hΓ hΓsq f x = f x*Γ := rfl

def cliffordLeftSection : CS →L[ℂ] CS :=
  sectionLeftCLM (BoundedContinuousFunction.const V Γ)

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordLeftSection_apply (f : CS) (x : V) :
    cliffordLeftSection Γ f x = Γ*f x := rfl

variable (q : G →* Q) (hq : Continuous q)
  (hFix : ∀ g : G, ∀ x : V, C.cliffordTransport (q g) x Γ = Γ)

local notation "η" => C.cliffordEta.pullbackGroup q hq

def cliffordRightGradingMultiplier : MeyerNest.RightGradingMultiplier η :=
  letI : ContinuousSMul Q V := ⟨C.continuous_smul⟩
  sectionCycleRightGrading C.cliffordSectionTransport Γ hΓ hΓsq (cliffordRadial (V := V))
    continuous_cliffordRadial cliffordRadial_norm_le C.cliffordCoefficientGrading
    (cliffordGrade V) cliffordSectionGrade_apply hGrade cliffordRadial_star cliffordRadial_grade
    cliffordRadialSquareDefect cliffordRadial_square C.cliffordRadialGroupDefect
    (fun g x => (C.cliffordRadialGroupDefect_apply g x).symm) C.continuous_cliffordRadialGroupDefect
    q hq hFix

end Bost.Lafforgue.Chart
