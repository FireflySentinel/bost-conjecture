module

public import Bost.MeyerNest.DeRhamStabilizerVector
public import Bost.MeyerNest.DeRhamStabilizerRange
public import Bost.MeyerNest.DeRhamStabilizerCommute
public import Bost.Almost.DeRhamHilbertCycle
public import Bost.Almost.DeRhamHilbertCutoff
public import Bost.Lafforgue.Poincare.EquivariantGraphCompact
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public noncomputable section

open Set MeasureTheory ContinuousLinearMap LinearPMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local instance stabilizerExponentE : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance stabilizerInnerE : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance stabilizerCompleteE : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem twistedHarmonicVector_even :
    C.deRhamHilbertParity (C.twistedHarmonicVector hs) = C.twistedHarmonicVector hs := by
  have h : C.deRhamHilbertParity (C.twistedCohomologyVector hs) = C.twistedCohomologyVector hs := by
    have h := C.twistLpEquiv_grading s (C.oneW hs)
    rw [C.wGrade_oneW hs] at h
    exact h.symm
  have he : ∀ x : L2, (C.deRhamHilbertParity : L2 ≃ₗᵢ[ℂ] L2).symm x = C.deRhamHilbertParity x := by
    intro x
    apply C.deRhamHilbertParity.injective
    rw [LinearIsometryEquiv.apply_symm_apply,C.deRhamHilbertParity_square]
  have hinv : ∀ x ∈ (C.twistedExteriorDerivative hs).toFun.range,
      (C.deRhamHilbertParity : L2 ≃ₗᵢ[ℂ] L2).symm x ∈ (C.twistedExteriorDerivative hs).toFun.range := by
    intro x hx
    rw [he x]
    exact C.twistedDerivativeRange_parity hs x hx
  exact @Dirac.harmonicRepresentative_fixed (Lp (Lam V) 2 C.vol) _ (stabilizerInnerE C) (stabilizerCompleteE C)
    (C.twistedExteriorDerivative hs) (C.twistedDerivativeRange_closed hs) C.deRhamHilbertParity
    (C.twistedCohomologyVector hs) h (C.twistedDerivativeRange_parity hs) hinv

end Bost.Lafforgue.Chart
