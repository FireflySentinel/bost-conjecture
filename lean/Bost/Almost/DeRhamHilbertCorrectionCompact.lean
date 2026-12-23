module

public import Bost.Almost.DeRhamHilbertCorrectionAmbient
public import Bost.Almost.DeRhamCorrectedTFinal
public import Bost.Almost.DeRhamCorrectionContinuity

@[expose] public section

noncomputable section
open Set Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] (C : Chart V Q) {s : ℝ} (n : ℕ)

local instance correctedHilbertCompactExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local notation "hp" => (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)
local instance correctedHilbertCompactInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance correctedHilbertCompactComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
variable (hA : ‖((s/n:ℝ):ℂ) • C.rhoWedgeOp 0 2*C.KOp (s:=0) hp‖ < 1)
local notation "S" => C.deRhamCorrectionAmbient (t:=0) (p:=2) hp s n hA
local notation "B" => C.deRhamCorrectedT (t:=0) (p:=2) hp s n hA
local notation "Sh" => ContinuousLinearEquiv.toContinuousLinearMap (C.correctedHilbertAmbient n hA)
local notation "Bh" => C.correctedHilbertRemainder n hA
local notation "U" => C.hilbertLinearRep

omit [IsTopologicalGroup Q] in
theorem correctedAmbient_translate_compact (g : Q) : IsCompactOperator (↑(Dirac.unitaryTranslateDefect U Sh g) : L2→L2) := by
  have h := C.deRhamCorrectionAmbient_groupCompact (s:=0) (p:=2) (by norm_num) hp g s n hA
  exact C.hilbertOperatorTransport_defect_compact (S).val g h

theorem correctedAmbient_translate_continuous : Continuous (Dirac.unitaryTranslateDefect U Sh) :=
  C.hilbertOperatorTransport_defect_continuous (S).val (C.deRhamCorrectionAmbient_groupContinuous (s:=0) (p:=2) hp s n hA)

omit [IsTopologicalGroup Q] in
theorem correctedRemainder_translate_compact (g : Q) : IsCompactOperator (↑(Dirac.unitaryTranslateDefect U Bh g) : L2→L2) :=
  C.hilbertOperatorTransport_defect_compact B g (C.correctedT_groupCompact (s:=0) (p:=2) (by norm_num) hp s n hA g)

theorem correctedRemainder_translate_continuous : Continuous (Dirac.unitaryTranslateDefect U Bh) :=
  C.hilbertOperatorTransport_defect_continuous B (C.deRhamCorrectedT_groupContinuous (s:=0) (p:=2) hp s n hA)

omit [IsTopologicalGroup Q] in
theorem correctedAmbient_commutator_compact (g : Q) : IsCompactOperator (↑(Sh*U g-U g*Sh) : L2→L2) :=
  @Dirac.unitaryCommutator_compact L2 Q _ _ _ U Sh (C.correctedAmbient_translate_compact n hA) g

theorem correctedAmbient_commutator_continuous : Continuous fun g => Sh*U g-U g*Sh :=
  @Dirac.unitaryCommutator_continuous L2 Q _ _ _ _ _ _ U C.hilbertLinearRep_unitary C.hilbertLinearRep_strong C.hilbertLinearRep_norm Sh
    (C.correctedAmbient_translate_compact n hA) (C.correctedAmbient_translate_continuous n hA)

omit [IsTopologicalGroup Q] in
theorem correctedRemainder_commutator_compact (g : Q) : IsCompactOperator (↑(Bh*U g-U g*Bh) : L2→L2) :=
  @Dirac.unitaryCommutator_compact L2 Q _ _ _ U Bh (C.correctedRemainder_translate_compact n hA) g

theorem correctedRemainder_commutator_continuous : Continuous fun g => Bh*U g-U g*Bh :=
  @Dirac.unitaryCommutator_continuous L2 Q _ _ _ _ _ _ U C.hilbertLinearRep_unitary C.hilbertLinearRep_strong C.hilbertLinearRep_norm Bh
    (C.correctedRemainder_translate_compact n hA) (C.correctedRemainder_translate_continuous n hA)

end Bost.Lafforgue.Chart
