module

public import Bost.Almost.TwistedHarmonic
public import Bost.Almost.DiracPhase

@[expose] public section

noncomputable section
open Set MeasureTheory LinearPMap ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Dirac

private theorem inverseSpectralBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)
    (h : ∃ c > 0, ∀ x : T.domain, (x : E) ∈ (pker T)ᗮ → ‖(x : E)‖ ≤ c * ‖T x‖) :
    ‖res hT-kernelProjection hT‖ < 1 := by
  obtain ⟨c,hc,hx⟩ := h
  exact (res_sub_kernelProjection_norm_le hT hc hx).trans_lt ((div_lt_one (by positivity)).2 (by linarith))

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local notation "L2" => Lp (Lam V) 2 C.vol
local instance deRhamPhaseExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance deRhamPhaseInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance deRhamPhaseComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem twistedDirac_kernel_finiteDimensional : FiniteDimensional ℂ (Dirac.pker (E := L2) (C.twistedDirac hs)) := by
  rw [C.twistedDirac_kernel hs]
  infer_instance

theorem twistedDirac_gap : ‖Dirac.res (C.twistedDirac_selfAdjoint hs)-
    Dirac.kernelProjection (C.twistedDirac_selfAdjoint hs)‖ < 1 :=
  @Dirac.inverseSpectralBound L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    (C.twistedDirac hs) (C.twistedDirac_selfAdjoint hs) (C.twistedDirac_spectral_bound hs)

def deRhamHilbertPhase : L2 →L[ℂ] L2 := Dirac.phase (C.twistedDirac_selfAdjoint hs)

theorem deRhamHilbertPhase_selfAdjoint : IsSelfAdjoint (C.deRhamHilbertPhase hs) :=
  Dirac.phase_isSelfAdjoint (C.twistedDirac_selfAdjoint hs)

theorem deRhamHilbertPhase_square : C.deRhamHilbertPhase hs * C.deRhamHilbertPhase hs =
    1 - Dirac.kernelProjection (C.twistedDirac_selfAdjoint hs) :=
  Dirac.phase_square (C.twistedDirac_selfAdjoint hs) (C.twistedDirac_gap hs)

theorem deRhamHilbertPhase_square_defect_compact :
    IsCompactOperator (↑(C.deRhamHilbertPhase hs * C.deRhamHilbertPhase hs-1) : L2 → L2) :=
  @Dirac.phase_square_defect_compact L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    (C.twistedDirac hs) (C.twistedDirac_selfAdjoint hs) (C.twistedDirac_kernel_finiteDimensional hs)
    (C.twistedDirac_gap hs)

end Bost.Lafforgue.Chart
