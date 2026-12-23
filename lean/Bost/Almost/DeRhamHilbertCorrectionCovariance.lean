module

public import Bost.Almost.DeRhamCorrectionCovariance
public import Bost.Almost.DeRhamHilbertGraphGroup

@[expose] public section

noncomputable section
open Set Topology MeasureTheory ContinuousLinearMap Bost.Analytic
open scoped ENNReal

namespace Bost.Lafforgue

variable {X Y G : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Group G]

theorem renormConjugation_mul_eq (e : X≃L[ℂ] Y) (T U : X→L[ℂ] X) : renormConjugation e (T*U)=renormConjugation e T*renormConjugation e U := by
  apply ContinuousLinearMap.ext
  intro x
  change e (T (U (e.symm x)))=e (T (e.symm (e (U (e.symm x)))))
  rw [e.symm_apply_apply]

theorem renormConjugation_defect (e : X≃L[ℂ] Y) (U : G→* (Y→L[ℂ] Y)) (V : G→X→L[ℂ] X) (h : ∀ g, renormConjugation e (V g)=U g) (T : X→L[ℂ] X) (g : G) :
    renormConjugation e T-U g*renormConjugation e T*U g⁻¹=renormConjugation e (T-V g*T*V g⁻¹) := by
  rw [map_sub,renormConjugation_mul_eq,renormConjugation_mul_eq,h,h]

theorem renormConjugation_neg_compact (e : X≃L[ℂ] Y) (T : X→L[ℂ] X) (h : IsCompactOperator T) : IsCompactOperator (renormConjugation e (-T)) := by
  exact (h.neg.comp_clm e.symm.toContinuousLinearMap).clm_comp e.toContinuousLinearMap

theorem renormConjugation_sub_swap_compact (e : X≃L[ℂ] Y) (T U : X→L[ℂ] X) (h : IsCompactOperator (T-U)) : IsCompactOperator (renormConjugation e (U-T)) := by
  rw [← neg_sub]
  exact renormConjugation_neg_compact e _ h

end Bost.Lafforgue

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] (C : Chart V Q)

local instance hilbertCovarianceExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local notation "X" => C.wLp 0 2
local notation "e" => C.zeroWeightedEquiv.toContinuousLinearEquiv
local instance hilbertCovarianceInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance hilbertCovarianceComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

def hilbertOperatorTransport : (X →L[ℂ] X) →L[ℂ] (L2 →L[ℂ] L2) := renormConjugation e

omit [IsTopologicalGroup Q] in
theorem hilbertOperatorTransport_compact (T : X →L[ℂ] X) (hT : IsCompactOperator T) :
    IsCompactOperator (↑(C.hilbertOperatorTransport T) : L2 → L2) := by
  change IsCompactOperator (↑((e).toContinuousLinearMap.comp (T.comp (e).symm.toContinuousLinearMap)) : L2 → L2)
  exact (hT.comp_clm (e).symm.toContinuousLinearMap).clm_comp (e).toContinuousLinearMap

omit [IsTopologicalGroup Q] in
theorem hilbertOperatorTransport_mul (T U : X →L[ℂ] X) :
    C.hilbertOperatorTransport (T*U)=C.hilbertOperatorTransport T*C.hilbertOperatorTransport U := by
  exact renormConjugation_mul_eq e T U

omit [IsTopologicalGroup Q] in
theorem hilbertOperatorTransport_chartAct (g : Q) : C.hilbertOperatorTransport (C.chartAct 0 2 g)=C.hilbertLinearRep g := rfl

omit [IsTopologicalGroup Q] in
theorem hilbertOperatorTransport_conjugation (g : Q) (T : X →L[ℂ] X) :
    Dirac.unitaryTranslateDefect C.hilbertLinearRep (C.hilbertOperatorTransport T) g=
      C.hilbertOperatorTransport (T-C.chartConjugation (s:=0) (p:=2) g T) := by
  exact @renormConjugation_defect X L2 Q _ _ _ _ _ e C.hilbertLinearRep (C.chartAct 0 2) C.hilbertOperatorTransport_chartAct T g

omit [IsTopologicalGroup Q] in
theorem hilbertOperatorTransport_defect_compact (T : X →L[ℂ] X) (g : Q) (hT : IsCompactOperator (↑(C.chartConjugation (s:=0) (p:=2) g T-T) : X → X)) :
    IsCompactOperator (↑(Dirac.unitaryTranslateDefect C.hilbertLinearRep (C.hilbertOperatorTransport T) g) : L2 → L2) := by
  have h := @renormConjugation_sub_swap_compact X L2 _ _ _ _ e (C.chartConjugation (s:=0) (p:=2) g T) T hT
  exact (C.hilbertOperatorTransport_conjugation g T).symm ▸ h

omit [IsTopologicalGroup Q] in
theorem hilbertOperatorTransport_defect_continuous (T : X →L[ℂ] X) (hT : Continuous fun g => C.chartConjugation (s:=0) (p:=2) g T) :
    Continuous (Dirac.unitaryTranslateDefect C.hilbertLinearRep (C.hilbertOperatorTransport T)) :=
  (C.hilbertOperatorTransport.continuous.comp (continuous_const.sub hT)).congr fun g => (C.hilbertOperatorTransport_conjugation g T).symm

end Bost.Lafforgue.Chart
