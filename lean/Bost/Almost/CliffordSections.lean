module

public import Bost.Almost.CliffordEta
public import Bost.Almost.CliffordProductCore
public import Bost.Almost.GradedExteriorCycleOn

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External Bost.KK.External.GradedExterior
open MeasureTheory ContinuousLinearMap TopologicalSpace
open scoped ZeroAtInfty ENNReal

namespace Bost.Lafforgue.Chart

open Dirac

local instance cliffordSectionsFibre (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : CStarAlgebra (CliffordFibre V) := cliffordFibreCStar V

local instance cliffordSectionsFibreNonUnital (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NonUnitalCStarAlgebra (CliffordFibre V) :=
  @CStarAlgebra.toNonUnitalCStarAlgebra (CliffordFibre V) (cliffordFibreCStar V)

local instance cliffordSectionsFibreSecondCountable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : SecondCountableTopology (CliffordFibre V) :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : CliffordFibre V → (Lam V →L[ℂ] Lam V))).secondCountableTopology

local instance cliffordSectionsExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def CliffSec (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : Type :=
  C₀(V,CliffordFibre V)

instance cliffSecAlgebra (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NonUnitalCStarAlgebra (CliffSec V) :=
  inferInstanceAs (NonUnitalCStarAlgebra C₀(V,CliffordFibre V))

instance cliffSecSeparable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    SeparableSpace (CliffSec V) :=
  inferInstanceAs (SeparableSpace C₀(V,CliffordFibre V))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q]
    [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q] (C : Chart V Q)

def cliffSecAction : IsometricAction ℂ Q (CliffSec V) := C.cliffordAction

instance cliffSecPreserves : (C.cliffSecAction).PreservesStar :=
  inferInstanceAs (C.cliffordAction).PreservesStar

def cliffSecGrading : CoefficientGrading C.cliffSecAction := C.cliffordCoefficientGrading

def cliffSecEta : GradedKasparovCycle.{0}
    (CoefficientGrading.trivial (IsometricAction.trivial : IsometricAction ℂ Q ℂ)) C.cliffSecGrading :=
  C.cliffordEta

def cliffSecEtaSection : C.cliffSecEta.E.hilbert.V →L[ℂ] CliffSec V :=
  ContinuousLinearMap.id ℂ C₀(V,CliffordFibre V)

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffSecEtaSection_surjective : Function.Surjective C.cliffSecEtaSection :=
  fun x => ⟨x,rfl⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffSecEtaSection_inner (x y : C.cliffSecEta.E.hilbert.V) :
    star (C.cliffSecEtaSection x) * C.cliffSecEtaSection y = C.cliffSecEta.E.hilbert.inner x y := by
  exact rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffSecEtaSection_grade (x : C.cliffSecEta.E.hilbert.V) :
    C.cliffSecEtaSection (C.cliffSecEta.grading x) = C.cliffSecGrading.grade (C.cliffSecEtaSection x) := by
  exact rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffSecEtaSection_act (g : Q) (x : C.cliffSecEta.E.hilbert.V) :
    C.cliffSecEtaSection (C.cliffSecEta.E.act g x) = C.cliffSecAction g (C.cliffSecEtaSection x) := by
  exact rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffSecEtaSection_representation (a : ℂ) (x : C.cliffSecEta.E.hilbert.V) :
    C.cliffSecEtaSection (C.cliffSecEta.representation a x) = a • C.cliffSecEtaSection x := by
  exact rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffSecEta_representation_one : C.cliffSecEta.representation 1 = 1 :=
  ContinuousLinearMap.ext fun x => one_smul ℂ x

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffSecEta_operator_selfAdjoint : star C.cliffSecEta.operator = C.cliffSecEta.operator := by
  have h : star C.cliffordEta.operator = C.cliffordEta.operator :=
    sectionMultiplierOp_star (cliffordRadial (V := V)) continuous_cliffordRadial
      cliffordRadial_norm_le cliffordRadial_star
  exact h

local notation "L2" => Lp (Lam V) 2 C.vol
local instance cliffordSectionsL2NormedAdd : NormedAddCommGroup L2 := MeasureTheory.Lp.instNormedAddCommGroup
local instance cliffordSectionsL2Complex : NormedSpace ℂ L2 := MeasureTheory.Lp.instNormedSpace
local instance cliffordSectionsInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordSectionsComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

variable {s : ℝ} (hs : C.region s 2)

def cliffSecDirac : GradedKasparovCycle.{0} C.cliffSecGrading
    (CoefficientGrading.trivial (IsometricAction.trivial : IsometricAction ℂ Q ℂ)) :=
  C.cliffordDirac hs

def cliffSecPhase : (C.cliffSecDirac hs).E.hilbert.adjointable :=
  (C.deRhamOrdinaryPhaseCycle hs).operator

def cliffSecParity : (C.cliffSecDirac hs).E.hilbert.adjointable :=
  (C.deRhamOrdinaryPhaseCycle hs).grading

theorem cliffSecParity_apply (v : (C.cliffSecDirac hs).E.hilbert.V) :
    (C.cliffSecParity hs).val v = (C.cliffSecDirac hs).moduleGrading.grading v := by
  exact rfl

def cliffSecRadial : (C.cliffSecDirac hs).E.hilbert.adjointable :=
  scalarAdjointableOperator C.radialCliffordMultiplier

theorem cliffSecDirac_dense :
    Dense (Submodule.span ℂ (Set.range fun p : CliffSec V × (C.cliffSecDirac hs).E.hilbert.V =>
      (C.cliffSecDirac hs).representation p.1 p.2) : Set (C.cliffSecDirac hs).E.hilbert.V) := by
  exact C.cliffordRepresentation_dense

theorem cliffSecRadial_creation (b : C.cliffSecEta.E.hilbert.V) (u : (C.cliffSecDirac hs).E.hilbert.V) :
    (C.cliffSecRadial hs).val ((C.cliffSecDirac hs).representation (C.cliffSecEtaSection b) u) =
      (C.cliffSecDirac hs).representation (C.cliffSecEtaSection (C.cliffSecEta.operator.val b)) u := by
  exact C.radialCliffordMultiplier_creation b u

theorem cliffSecDirac_operator_selfAdjoint :
    star (C.cliffSecDirac hs).operator = (C.cliffSecDirac hs).operator := by
  have h : star (C.cliffordDirac hs).operator = (C.cliffordDirac hs).operator := by
    apply Subtype.ext
    exact (scalarAdjointableOperator_star _).trans
      (isSelfAdjoint_btr (C.unweightedDirac_selfAdjoint hs)).star_eq
  exact h

theorem cliffSecDirac_connection
    (hPos : PositiveAnticommutator C.radialCliffordMultiplier (C.deRhamHilbertPhase hs)) (b : CliffSec V) :
    (Embedded.repAdjHom (C.cliffSecDirac hs) b * (C.cliffSecDirac hs).operator -
      C.cliffSecPhase hs * Embedded.repAdjHom (C.cliffSecDirac hs) (C.cliffSecGrading.grade b)).val ∈
        (C.cliffSecDirac hs).E.hilbert.compactOperators := by
  have h := C.cliffordProductWitnessCore hs (C.unweightedBtr_cliffordGraded_compact hs) hPos
  have hΔ := h.2.2.2.2.2.1 b
  have he (M : HilbertModule ℂ ℂ) : M.mixedCompactOperators M = M.compactOperators := by
    have h₁ (p : M.V × M.V) : M.mixedRankOne M p.1 p.2 = M.rankOne p.1 p.2 :=
      ContinuousLinearMap.ext fun _ => rfl
    simp only [HilbertModule.mixedCompactOperators,HilbertModule.compactOperators,h₁]
  rw [← he]
  exact hΔ

end Bost.Lafforgue.Chart
