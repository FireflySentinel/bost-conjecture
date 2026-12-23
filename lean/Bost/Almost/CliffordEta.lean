module

public import Bost.Almost.CliffordRadial
public import Bost.Analytic.GradedSectionMultiplier
public import Bost.KK.SuspensionAlgebra

@[expose] public noncomputable section

open ContinuousLinearMap Bost.Analytic Bost.Lafforgue.Dirac TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  [IsTopologicalGroup Q] [LocallyCompactSpace Q] (C : Chart V Q)

local notation "CF" => CliffordFibre V
local notation "CS" => C₀(V, CF)


local instance cliffordEtaFibre : CStarAlgebra CF := cliffordFibreCStar V
local instance cliffordEtaFibreSecondCountable : SecondCountableTopology CF := by
  have h : Topology.IsEmbedding (Subtype.val : CF → (Lam V →L[ℂ] Lam V)) :=
    Topology.IsEmbedding.subtypeVal
  exact h.secondCountableTopology

def cliffordCoefficientGrading : CoefficientGrading C.cliffordAction where
  grade := cliffordSectionGrade (V := V)
  involutive := cliffordSectionGrade_square
  equivariant := C.cliffordAction_grade

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordRadial_star (x : V) : star (cliffordRadial x) = cliffordRadial x :=
  Subtype.ext (isSelfAdjoint_cliff (cliffordRadialVector x)).star_eq

def cliffordEta : GradedKasparovCycle
    (CoefficientGrading.trivial (IsometricAction.trivial : IsometricAction ℂ Q ℂ))
    C.cliffordCoefficientGrading := by
  letI : ContinuousSMul Q V := ⟨C.continuous_smul⟩
  exact gradedSectionMultiplierCycle C.cliffordSectionTransport (cliffordRadial (V := V))
    continuous_cliffordRadial cliffordRadial_norm_le C.cliffordCoefficientGrading
    (cliffordGrade V) cliffordSectionGrade_apply cliffordRadial_star cliffordRadial_grade
    cliffordRadialSquareDefect cliffordRadial_square C.cliffordRadialGroupDefect
    (fun g x => (C.cliffordRadialGroupDefect_apply g x).symm) C.continuous_cliffordRadialGroupDefect

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordEta_operator_apply (f : CS) :
    C.cliffordEta.operator.val f = (sectionMultiplierOp (cliffordRadial (V := V))
      continuous_cliffordRadial cliffordRadial_norm_le).val f := rfl

end Bost.Lafforgue.Chart
