module

public import Bost.Almost.DeRhamGroupCompact
public import Bost.Almost.DeRhamGroupContinuity
public import Bost.Almost.DeRhamPhaseGrading
public import Bost.Almost.ScalarHilbertFredholm

@[expose] public section

noncomputable section
open Set Topology MeasureTheory LinearPMap ContinuousLinearMap Bost.Analytic
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] (C : Chart V Q)

local instance deRhamHilbertCycleExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance deRhamHilbertCycleInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance deRhamHilbertCycleComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

omit [IsTopologicalGroup Q] in
theorem deRhamHilbertParityOperator_sq : C.deRhamParityOperator*C.deRhamParityOperator=1 := by
  apply ContinuousLinearMap.ext
  intro x
  exact C.deRhamHilbertParity_square x

omit [IsTopologicalGroup Q] in
theorem deRhamHilbertParity_translate (g : Q) :
    scalarFredholmTranslate C.deRhamHilbertAct g C.deRhamParityOperator=C.deRhamParityOperator := by
  apply ContinuousLinearMap.ext
  intro x
  change C.deRhamHilbertAct g (C.deRhamHilbertParity (C.deRhamHilbertAct g⁻¹ x)) = C.deRhamHilbertParity x
  rw [← C.deRhamHilbertParity_act,← C.deRhamHilbertAct_mul,mul_inv_cancel,C.deRhamHilbertAct_one]

variable {s : ℝ} (hs : C.region s 2)

private theorem translate_compact_of_commutator {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U V₁ F : H →L[ℂ] H) (h : U*V₁=1) (hF : IsCompactOperator (↑(F*U-U*F) : H → H)) :
    IsCompactOperator (↑(U*F*V₁-F) : H → H) := by
  have he : U*F*V₁-F = -(F*U-U*F)*V₁ := by rw [neg_sub,sub_mul,mul_assoc F U V₁,h,mul_one]
  rw [he]
  exact hF.neg.comp_clm V₁

omit [IsTopologicalGroup Q] in
theorem deRhamHilbertPhase_translate_compact (g : Q) :
    IsCompactOperator (↑(scalarFredholmTranslate C.deRhamHilbertAct g (C.deRhamHilbertPhase hs)-C.deRhamHilbertPhase hs) : L2 → L2) := by
  let U := C.deRhamHilbertGroupOperator g
  let V₁ := C.deRhamHilbertGroupOperator g⁻¹
  let F := C.deRhamHilbertPhase hs
  have h : U*V₁=1 := by
    have h' := (Unitary.mem_iff.mp (C.deRhamHilbertUnitary g)).2
    rw [C.deRhamHilbertGroupOperator_star] at h'
    exact h'
  exact @translate_compact_of_commutator L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (NormedSpace ℂ L2)) U V₁ F h (C.deRhamHilbertPhase_group_commutator_compact hs g)

theorem deRhamHilbertPhase_translate_continuous :
    Continuous fun g => scalarFredholmTranslate C.deRhamHilbertAct g (C.deRhamHilbertPhase hs) := by
  refine (C.deRhamHilbertPhase_conjugate_continuous hs).congr fun g => ?_
  exact C.deRhamHilbertConjugation_eq g (C.deRhamHilbertPhase hs)

def deRhamOrdinaryPhaseCycle : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ Q ℂ)
    (IsometricAction.trivial : IsometricAction ℂ Q ℂ) :=
  @continuousScalarFredholmCycle L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2)) Q _ _
    C.deRhamHilbertAct C.deRhamHilbertAct_one C.deRhamHilbertAct_mul C.deRhamParityOperator (C.deRhamHilbertPhase hs)
    C.deRhamHilbertParity_selfAdjoint (C.deRhamHilbertPhase_selfAdjoint hs) C.deRhamHilbertParityOperator_sq
    (C.deRhamHilbertPhase_odd hs) C.deRhamHilbertParity_translate
    (C.deRhamHilbertPhase_square_defect_compact hs) (C.deRhamHilbertPhase_translate_compact hs)
    (C.deRhamHilbertPhase_translate_continuous hs) C.deRhamHilbertAct_continuous C.deRhamHilbert_countablyGenerated

end Bost.Lafforgue.Chart
