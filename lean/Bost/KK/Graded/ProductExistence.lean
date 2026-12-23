module

public import Bost.KK.Graded.Ordinary
public import Bost.KK.Graded.ProductCycle

@[expose] public noncomputable section

namespace Bost.Analytic.GradedKasparovCycle

open Bost.KK.Graded Bost.KK.Uniqueness Bost.Statement MeasureTheory MeasureTheory.Measure TopologicalSpace

section Product

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [PartialOrder C] [StarOrderedRing C] [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
  [β.PreservesStar] [γ.PreservesStar]
  (d : GradedKasparovCycle (CoefficientGrading.trivial α) κB)
  (c : GradedKasparovCycle κB κC)

local notation "M" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "H" => c.correspondence.tensorHilbert d.E.hilbert
local notation "E" => c.correspondence.tensorEquivariant d.E
local notation "L" => HilbertModule.adjointable (H)
local notation "amp" => c.correspondence.tensorAmpHom (M)
local notation "col" => c.correspondence.generalTensorCreation (M)
local notation "grade" => GradedModuleData.gradeConjHom (d.tensorModuleGrading c)
local notation "j" => d.tensorModuleGrading c

local instance existProductOrder : PartialOrder L := CStarAlgebra.spectralOrder _
local instance existProductStarOrder : StarOrderedRing L := CStarAlgebra.spectralOrderedRing _

variable (Q : (HilbertModule.adjointable (c.correspondence.tensorHilbert d.E.hilbert))) (w : gradedProductPartition d c Q)
  (hd : star d.operator=d.operator) (hQ : star Q=Q)
  (hOdd : (GradedModuleData.gradeConjHom (d.tensorModuleGrading c)) Q=-Q) (hCont : Continuous fun g : G => (c.correspondence.tensorEquivariant d.E).translate g w.operator)

local notation "z" => productCycleOfPartition d c Q w hd hQ hOdd hCont

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] in
theorem productCycleOfPartition_witness [SeparableSpace (M).V]
    (hConn : c.GeneralTensorConnection d Q) : GradedCycleProductWith κB d c z col := by
  refine ⟨c.correspondence.generalTensorCreation_inner (M),
    c.correspondence.generalTensorCreation_dense (M),
    c.correspondence.tensorRepresentation_creation d.correspondence,
    tensorGradeMap_creation d c,c.correspondence.tensorEquivariant_creation d.E,?_,?_⟩
  · intro x
    have h := productPartition_connection d c Q w hd hQ hConn (d.grading x)
    change w.operator.val.comp (col (d.grading x)) - (col (d.grading (d.grading x))).comp c.operator.val ∈
      (N).mixedCompactOperators (H) at h
    rw [d.grading_square] at h
    have h' := ((N).mixedCompactOperators (H)).neg_mem h
    rw [neg_sub] at h'
    exact h'
  · exact ⟨amp d.operator,c.correspondence.tensorAmpHom_creation (M) d.operator,
      productPartition_positive d c Q w hd hQ⟩

end Product

end Bost.Analytic.GradedKasparovCycle
