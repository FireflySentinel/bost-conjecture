module

public import Bost.KK.Graded.ConnectionExistence
public import Bost.KK.Graded.TensorAveraging
public import Bost.KK.Graded.GradeCovariance
public import Bost.KK.Existence.Separable
public import Bost.LocallyCompact.NormContinuousEndomorphisms

@[expose] public noncomputable section

namespace Bost.Analytic.GradedKasparovCycle

open Bost.Statement MeasureTheory MeasureTheory.Measure TopologicalSpace

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κA : CoefficientGrading α} {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
  (d : GradedKasparovCycle κA κB) (c : GradedKasparovCycle κB κC)
  [β.PreservesStar] [γ.PreservesStar]

local notation "H" => c.correspondence.tensorHilbert d.E.hilbert
local notation "E" => c.correspondence.tensorEquivariant d.E
local notation "D" => HilbertModule.adjointable (H)
local notation "J" => d.tensorModuleGrading c

local instance gradedSelectModuleReal : NormedSpace ℝ (E).hilbert.V := NormedSpace.restrictScalars ℝ ℂ _
local instance gradedSelectModuleTower : IsScalarTower ℝ ℂ (E).hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

variable [SeparableSpace d.E.hilbert.V] (μ : Measure G) [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]

include μ in
theorem exists_continuousGradedConnection
    (hc : star c.operator=c.operator) (hC : Continuous fun g : G => c.E.translate g c.operator) :
    ∃ Q : D, star Q=Q ∧ (J).gradeConj Q=-Q ∧ c.GeneralTensorConnection d Q ∧
      Continuous (fun g : G => (E).translate g Q) := by
  let : c.E.StronglyContinuous := c.continuous_module
  let : d.E.StronglyContinuous := d.continuous_module
  obtain ⟨R,hR,hConn⟩ := exists_gradedConnection d c hc
  obtain ⟨w,hw⟩ := Bost.LocallyCompact.exists_haarAveragingWeight μ
  let R' : D := (E).averageAdjointableL1 μ R w
  have hR's : star R'=R' := (c.averageGeneralTensorConnection_selfAdjoint d μ R hR w).star_eq
  have hR'conn : c.GeneralTensorConnection d R' :=
    c.averageGeneralTensorConnection_isConnection d μ hc R hConn
      (continuous_subtype_val.comp hC) w hw
  have hR'cont : Continuous fun g : G => (E).translate g R' :=
    (E).continuous_translate_averageAdjointableL1 μ R w
  let Q : D := (1/2:ℂ) • (R'-(J).gradeConj R')
  have hQcont : Continuous fun g : G => (E).translate g Q := by
    have h := hR'cont.sub ((J).gradeConjHom_continuous.comp hR'cont)
    refine (h.const_smul (1/2:ℂ)).congr fun g => ?_
    change (1/2:ℂ) • ((E).translate g R'-(J).gradeConj ((E).translate g R')) =
      (E).conjugationStarAlgHom g ((1/2:ℂ) • (R'-(J).gradeConj R'))
    rw [map_smul,map_sub,← (J).gradeConj_translate]
    rfl
  have h := oddConnection d c R' hR's hR'conn
  exact ⟨Q,h.1,h.2.1,h.2.2,hQcont⟩

end Bost.Analytic.GradedKasparovCycle
