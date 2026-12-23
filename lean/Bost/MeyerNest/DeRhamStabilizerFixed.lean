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

local instance stabilizerExponentF : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance stabilizerInnerF : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance stabilizerCompleteF : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem twistedHarmonicVector_fixed (g : Q) (hg : g • (0 : V) = 0) :
    C.deRhamHilbertAct g (C.twistedHarmonicVector hs) = C.twistedHarmonicVector hs := by
  have hinv : ∀ x ∈ (C.twistedExteriorDerivative hs).toFun.range,
      (C.deRhamHilbertAct g).symm x ∈ (C.twistedExteriorDerivative hs).toFun.range := by
    intro x hx
    rw [C.deRhamHilbertAct_symm g]
    exact C.twistedDerivativeRange_act hs g⁻¹ (inverse_smul_zero g hg) x hx
  exact @Dirac.harmonicRepresentative_fixed (Lp (Lam V) 2 C.vol) _ (stabilizerInnerF C) (stabilizerCompleteF C)
    (C.twistedExteriorDerivative hs) (C.twistedDerivativeRange_closed hs) (C.deRhamHilbertAct g)
    (C.twistedCohomologyVector hs) (C.twistedCohomologyVector_fixed hs g hg)
    (C.twistedDerivativeRange_act hs g hg) hinv

end Bost.Lafforgue.Chart
