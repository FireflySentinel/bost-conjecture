module

public import Bost.Almost.CliffordEta
public import Bost.Almost.CliffordPhaseConnection
public import Bost.Almost.UntwistedDiracCovariance
public import Bost.Almost.GradedScalarCycle

@[expose] public noncomputable section

open Bost.Analytic Bost.Lafforgue.Dirac MeasureTheory ContinuousLinearMap LinearPMap
open scoped ENNReal ZeroAtInfty

namespace Bost.Lafforgue.Dirac

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)

theorem btr_square_mul_compact (Y : H →L[ℂ] H) (hY : IsCompactOperator (res hT*Y)) :
    IsCompactOperator (↑((btr hT*btr hT-1)*Y) : H → H) := by
  rw [btr_mul_btr,sub_right_comm,sub_self,zero_sub,neg_mul]
  exact hY.neg

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] [LocallyCompactSpace Q] (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local notation "L2" => Lp (Lam V) 2 C.vol
local notation "CS" => C₀(V, CliffordFibre V)
local instance cliffordDiracExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordDiracInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordDiracComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local instance cliffordDiracFibre : CStarAlgebra (CliffordFibre V) := cliffordFibreCStar V
local instance cliffordDiracFibreNonUnital : NonUnitalCStarAlgebra (CliffordFibre V) :=
  @CStarAlgebra.toNonUnitalCStarAlgebra (CliffordFibre V) (cliffordFibreCStar V)
local instance cliffordDiracSections : NonUnitalCStarAlgebra CS := inferInstance

local notation "F" => Dirac.btr (C.unweightedDirac_selfAdjoint hs)
local notation "κ" => C.cliffordCoefficientGrading

omit [IsTopologicalGroup Q] [LocallyCompactSpace Q] in
theorem unweightedBtr_clifford_square_compact (f : CS) :
    IsCompactOperator (↑(((F)*(F)-1)*C.cliffordMultiply f) : L2 → L2) :=
  @btr_square_mul_compact L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    (C.unweightedDirac hs) (C.unweightedDirac_selfAdjoint hs) (C.cliffordMultiply f)
    (C.res_unweighted_cliffordMultiply_compact hs f)

omit [IsTopologicalGroup Q] [LocallyCompactSpace Q] in
theorem unweightedBtr_clifford_odd (x : L2) :
    C.deRhamHilbertParity ((F) x) = -(F) (C.deRhamHilbertParity x) := by
  have h := DFunLike.congr_fun (C.unweightedBtr_odd hs) x
  change (F) (C.deRhamHilbertParity x) = -C.deRhamHilbertParity ((F) x) at h
  exact neg_eq_iff_eq_neg.mp h.symm

def cliffordDiracCycleCore
    (hComm : ∀ f : CS, IsCompactOperator (↑((F)*C.cliffordMultiply f-
      C.cliffordMultiply (cliffordSectionGrade (V:=V) f)*(F)) : L2 → L2)) :
    GradedKasparovCycle (κ) (CoefficientGrading.trivial (IsometricAction.trivial : IsometricAction ℂ Q ℂ)) :=
  @gradedScalarFredholmCycleGroupInvariant L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    Q CS _ _ _ C.cliffordAction (κ) C.deRhamHilbertAct C.deRhamHilbertAct_one C.deRhamHilbertAct_mul
    C.deRhamHilbertParity.toLinearIsometry C.deRhamHilbertParity_square C.deRhamHilbertParity_act
    C.cliffordRepresentation C.cliffordRepresentation_grade C.cliffordRepresentation_equivariant
    (F) (Dirac.isSelfAdjoint_btr (C.unweightedDirac_selfAdjoint hs))
    (C.unweightedBtr_clifford_odd hs) hComm (C.unweightedBtr_clifford_square_compact hs)
    C.cliffordAction_stronglyContinuous C.deRhamHilbertAct_continuous C.deRhamHilbert_countablyGenerated
    (C.unweightedBtr_equivariant hs)

end Bost.Lafforgue.Chart
