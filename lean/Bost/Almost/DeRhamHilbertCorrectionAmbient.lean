module

public import Bost.Almost.DeRhamCorrectedCycleDBasic
public import Bost.Almost.DeRhamHilbertCorrectionCovariance
public import Bost.Almost.DeRhamCorrectionGrading

@[expose] public section

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem renormConjugation_commute (e : X≃L[ℂ] Y) {T U : X→L[ℂ] X} (h : Commute T U) :
    Commute (renormConjugation e T) (renormConjugation e U) := by
  exact (renormConjugation_mul_eq e T U).symm.trans (congrArg (renormConjugation e) h.eq |>.trans (renormConjugation_mul_eq e U T))

end Bost.Lafforgue

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (n : ℕ)

local instance correctedHilbertAmbientExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local notation "hp" => (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)
variable (hA : ‖((s/n:ℝ):ℂ) • C.rhoWedgeOp 0 2*C.KOp (s:=0) hp‖ < 1)
local notation "Sa" => unitCLE (C.deRhamCorrectionAmbient (t:=0) (p:=2) hp s n hA)
local notation "T" => C.deRhamCorrectedT (t:=0) (p:=2) hp s n hA
local notation "e" => C.zeroWeightedEquiv.toContinuousLinearEquiv

def correctedHilbertAmbient : L2 ≃L[ℂ] L2 := ((e).symm.trans Sa).trans e

def correctedHilbertRemainder : L2 →L[ℂ] L2 := C.hilbertOperatorTransport T

theorem correctedHilbertAmbient_transport : (C.correctedHilbertAmbient n hA).toContinuousLinearMap =
    C.hilbertOperatorTransport (Sa).toContinuousLinearMap := rfl

theorem hilbertParity_transport : C.hilbertOperatorTransport (C.weightedFormGrading 0 2)=C.deRhamParityOperator := rfl

theorem correctedHilbertAmbient_even : Commute (C.correctedHilbertAmbient n hA).toContinuousLinearMap C.deRhamParityOperator := by
  exact @renormConjugation_commute (C.wLp 0 2) L2 _ _ _ _ e (Sa).toContinuousLinearMap (C.weightedFormGrading 0 2)
    (C.correctionAmbient_even (s:=0) (p:=2) hp s n hA)

end Bost.Lafforgue.Chart
