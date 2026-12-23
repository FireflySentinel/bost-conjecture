module

public import Bost.LocallyCompact.HaarTensorProductPartition
public import Bost.LocallyCompact.KasparovTensorConnectionAveraging
public import Bost.Analytic.InternalTensorGradedConnection
public import Bost.Analytic.GradedCalkinProductContinuity

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra

namespace Bost.Analytic.KasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    [α.StronglyContinuous] (c : KasparovCycle β γ) (hunit : c.representation 1=1) (d : KasparovCycle α β)
    [c.E.StronglyContinuous] [d.E.StronglyContinuous]

local notation "M" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit (M)
local notation "ET" => c.equivariantInternalTensor hunit d.E
local notation "D" => HilbertModule.adjointable (T)
local notation "Γ" => c.internalTensorGrading hunit (M) d.grading
local notation "P" => c.completedAmplificationHom hunit (M) d.operator
local notation "π" => c.internalTensorRepresentation hunit d
local notation "J" => HilbertModule.compactClosedStarIdeal (T)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "τ" => c.tensorConjugation hunit d

local instance tensorExistenceAdjointableOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance tensorExistenceAdjointableStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _
local instance tensorExistenceContinuous : (ET).StronglyContinuous := c.equivariantInternalTensor_stronglyContinuous hunit d.E

variable [NormedSpace ℝ C] [IsScalarTower ℝ ℂ C]
    [NormedSpace ℝ (c.equivariantInternalTensor hunit d.E).hilbert.V] [IsScalarTower ℝ ℂ (c.equivariantInternalTensor hunit d.E).hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]


omit [NormedSpace ℝ (ET).hilbert.V] [IsScalarTower ℝ ℂ (ET).hilbert.V] in
include μ in
theorem exists_haarKasparovProductPartition [SeparableSpace A] [SeparableSpace (M).V] [SeparableSpace (T).V]
    (hC : IsSelfAdjoint c.operator)
    (hCCont : c.operator ∈ c.E.normContinuousEndomorphisms)
    (hD : IsSelfAdjoint d.operator) (hDCont : d.operator ∈ d.E.normContinuousEndomorphisms) :
    ∃ Q : D, c.IsTensorConnection hunit d Q ∧ IsSelfAdjoint Q ∧ (Γ)*Q=-(Q*(Γ)) ∧
      Q ∈ (ET).normContinuousEndomorphisms ∧
      ∃ w : InternalTensorProductPartition c hunit d Q,
        Continuous (fun g : G => (τ) g (GradedCalkinProductPartition.operator w)) := by
  obtain ⟨Q,hQ,hQodd,hConn⟩ := c.exists_selfAdjointGradedConnectionOfBounded hunit (M) hC
    d.grading d.grading_star d.grading_square
  obtain ⟨w,hw⟩ := Bost.LocallyCompact.exists_haarAveragingWeight μ
  let Q' : D := (ET).averageAdjointableL1 μ Q w
  have hFC : Continuous (fun g : G => c.E.translateMap g c.operator.val) :=
    continuous_subtype_val.comp hCCont
  have hQ' : c.IsTensorConnection hunit d Q' := c.averageTensorConnection_isConnection hunit d μ Q hConn hFC w hw
  have hSelf : IsSelfAdjoint Q' := c.averageTensorConnection_selfAdjoint hunit d μ Q hQ w
  have hOdd : (Γ)*Q'=-(Q'*(Γ)) := c.averageTensorConnection_odd hunit d μ Q hQodd w
  have hCont : Q' ∈ (ET).normContinuousEndomorphisms := (ET).continuous_translate_averageAdjointableL1 μ Q w
  obtain ⟨w,hm,hn⟩ := c.exists_haarTensorProductPartitionWithContinuity hunit d μ Q' hQ' hSelf hOdd hCont hD hDCont
  have hP : Continuous fun g : G => (τ) g (P) := c.normContinuous_amplification hunit d d.operator hDCont
  exact ⟨Q',hQ',hSelf,hOdd,hCont,w,GradedCalkinProductPartition.continuous_operator_orbit w (τ) hm hn hP hCont⟩

include μ in
theorem exists_haarKasparovProductOperator [SeparableSpace A] [SeparableSpace (M).V] [SeparableSpace (T).V]
    (hC : IsSelfAdjoint c.operator)
    (hCCont : c.operator ∈ c.E.normContinuousEndomorphisms)
    (hD : IsSelfAdjoint d.operator) (hDCont : d.operator ∈ d.E.normContinuousEndomorphisms) :
    ∃ Q : D, ∃ hQ : IsSelfAdjoint Q, ∃ hOdd : (Γ)*Q=-(Q*(Γ)),
      ∃ w : InternalTensorProductPartition c hunit d Q, ∃ u : KasparovCycle α γ,
        u=InternalTensorProductPartition.cycleOfProductPartition c hunit d w hD hQ hOdd ∧
        c.IsTensorConnection hunit d (GradedCalkinProductPartition.operator w) ∧
        (∀ a : A, let F := GradedCalkinProductPartition.operator w
          0 ≤ (q) (star ((π) a)*((P)*F+F*(P))*((π) a))) := by
  obtain ⟨Q,hConn,hQ,hOdd,_,w,_⟩ := c.exists_haarKasparovProductPartition hunit d μ hC hCCont hD hDCont
  refine ⟨Q,hQ,hOdd,w,_,rfl,?_,?_⟩
  · exact InternalTensorProductPartition.partitionProductOperator_connection c hunit d w hD hQ hConn
  · exact InternalTensorProductPartition.cycleOfProductPartition_positive c hunit d w hD hQ

include μ in
theorem exists_haarKasparovContinuousProductCycle [γ.StronglyContinuous]
    [SeparableSpace A] [SeparableSpace (M).V] [SeparableSpace (T).V]
    (hC : IsSelfAdjoint c.operator) (hCCont : c.operator ∈ c.E.normContinuousEndomorphisms)
    (hD : IsSelfAdjoint d.operator) (hDCont : d.operator ∈ d.E.normContinuousEndomorphisms) :
    ∃ Q : D, ∃ hQ : IsSelfAdjoint Q, ∃ hOdd : (Γ)*Q=-(Q*(Γ)),
      ∃ w : InternalTensorProductPartition c hunit d Q, ∃ u : ContinuousKasparovCycle α γ,
        u.toKasparovCycle=InternalTensorProductPartition.cycleOfProductPartition c hunit d w hD hQ hOdd ∧
        Continuous (fun g : G => u.E.translate g u.operator) ∧
        c.IsTensorConnection hunit d (GradedCalkinProductPartition.operator w) ∧
        (∀ a : A, let F := GradedCalkinProductPartition.operator w
          0 ≤ (q) (star ((π) a)*((P)*F+F*(P))*((π) a))) := by
  obtain ⟨Q,hConn,hQ,hOdd,_,w,hOrbit⟩ := c.exists_haarKasparovProductPartition hunit d μ hC hCCont hD hDCont
  let u := InternalTensorProductPartition.cycleOfProductPartition c hunit d w hD hQ hOdd
  let v : ContinuousKasparovCycle α γ :=
    { toKasparovCycle := u
      continuous_domain := inferInstance
      continuous_codomain := inferInstance
      continuous_module := c.equivariantInternalTensor_stronglyContinuous hunit d.E
      continuous_equivariance_defect := fun a => by
        have h := continuous_subtype_val.comp hOrbit
        exact (h.sub continuous_const).mul continuous_const }
  exact ⟨Q,hQ,hOdd,w,v,rfl,hOrbit,InternalTensorProductPartition.partitionProductOperator_connection c hunit d w hD hQ hConn,
    InternalTensorProductPartition.cycleOfProductPartition_positive c hunit d w hD hQ⟩

end Bost.Analytic.KasparovCycle
