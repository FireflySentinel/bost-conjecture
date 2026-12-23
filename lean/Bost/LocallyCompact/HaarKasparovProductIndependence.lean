module

public import Bost.LocallyCompact.HaarConnectionFamilyWeights
public import Bost.LocallyCompact.HaarTensorProductPartition
public import Bost.LocallyCompact.InternalTensorPartitionIndependence
public import Bost.LocallyCompact.InternalTensorProductCompactDifference

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra

namespace Bost.Analytic.KasparovCycle

variable {G A B C I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    [α.StronglyContinuous] (c : KasparovCycle β γ) (hunit : c.representation 1=1) (d : KasparovCycle α β)
    [c.E.StronglyContinuous] [d.E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ]

local notation "M" => d.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit (M)
local notation "ET" => c.equivariantInternalTensor hunit d.E
local notation "D" => HilbertModule.adjointable (T)
local notation "Γ" => c.internalTensorGrading hunit (M) d.grading
local notation "J" => HilbertModule.compactClosedStarIdeal (T)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)

local instance tensorIndependenceOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance tensorIndependenceStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _


include μ in
theorem exists_haarSharedTensorPartitions [Finite I] [Nonempty I]
    [SeparableSpace A] [SeparableSpace (M).V] [SeparableSpace (T).V] (Q : I → D)
    (hConn : ∀ i, c.IsTensorConnection hunit d (Q i))
    (hQ : ∀ i, IsSelfAdjoint (Q i)) (hOdd : ∀ i, (Γ)*Q i=-(Q i*(Γ)))
    (hQC : ∀ i, Q i ∈ (ET).normContinuousEndomorphisms)
    (hP : IsSelfAdjoint d.operator) (hPC : d.operator ∈ d.E.normContinuousEndomorphisms) :
    ∃ w : (i : I) → InternalTensorProductPartition c hunit d (Q i), ∀ i j,
      (GradedCalkinProductPartition.operator (w j)-GradedCalkinProductPartition.operator (w i)) ∈
        (T).compactIdeal := by
  obtain ⟨m,n,hm,hn,hOne,hmC,hnC,hEq,hA,hB,hDiff,hComP,hComQ,hComπ⟩ :=
    c.exists_haarConnectionFamilyWeights hunit d μ Q hConn hQ hQC hP hPC
  have hW (i : I) := c.tensorProductPartitionOfWeights hunit d (Q i) (hOdd i) m n hm hn hOne
    hmC hnC hEq hA (hB i) hComP (hComQ i) hComπ
  choose w hwM hwN _ _ using hW
  refine ⟨w,fun i j => c.compact_tensorProductOperator_sub hunit d (w i) (w j) hP (hQ i) (hQ j)
    ((hwM i).trans (hwM j).symm) ((hwN i).trans (hwN j).symm) ?_⟩
  have hX : (Γ)*(Q j-Q i)=gradedSign true ((Q j-Q i)*(Γ)) := by
    simp only [gradedSign,ite_true,mul_sub,sub_mul,hOdd,neg_sub]
    abel
  have hX' : (q) (Γ)*(q) (Q j-Q i)=gradedSign true ((q) (Q j-Q i)*(q) (Γ)) := by
    simpa only [gradedSign,ite_true,map_mul,map_neg] using congrArg (q) hX
  have hZero : (q) n*(q) (Q j-Q i)=0 := by
    rw [← map_mul]
    exact (J).quotientStarHom_eq_zero.mpr (hDiff j i)
  rw [hwN i,← map_sub (q),map_gradingEvenPart]
  exact gradingEvenPart_mul_eq_zero true hX' hZero

include μ in
theorem haarTensorProducts_homotopyEqv [SeparableSpace A] [SeparableSpace (M).V] [SeparableSpace (T).V]
    {Q R : D} (w : InternalTensorProductPartition c hunit d Q) (v : InternalTensorProductPartition c hunit d R)
    (hCQ : c.IsTensorConnection hunit d Q) (hCR : c.IsTensorConnection hunit d R)
    (hQ : IsSelfAdjoint Q) (hR : IsSelfAdjoint R)
    (hoQ : (Γ)*Q=-(Q*(Γ))) (hoR : (Γ)*R=-(R*(Γ)))
    (hQC : Q ∈ (ET).normContinuousEndomorphisms) (hRC : R ∈ (ET).normContinuousEndomorphisms)
    (hP : IsSelfAdjoint d.operator) (hPC : d.operator ∈ d.E.normContinuousEndomorphisms) :
    Relation.EqvGen (fun x y : KasparovCycle α γ => Nonempty (KasparovHomotopy x y))
      (InternalTensorProductPartition.cycleOfProductPartition c hunit d w hP hQ hoQ)
      (InternalTensorProductPartition.cycleOfProductPartition c hunit d v hP hR hoR) := by
  let F (b : Bool) : D := b.rec Q R
  have h₁ : ∀ b, c.IsTensorConnection hunit d (F b) := fun b => by cases b; exact hCQ; exact hCR
  have h₂ : ∀ b, IsSelfAdjoint (F b) := fun b => by cases b; exact hQ; exact hR
  have h₃ : ∀ b, (Γ)*F b=-(F b*(Γ)) := fun b => by cases b; exact hoQ; exact hoR
  have h₄ : ∀ b, F b ∈ (ET).normContinuousEndomorphisms := fun b => by cases b; exact hQC; exact hRC
  obtain ⟨z,hz⟩ := c.exists_haarSharedTensorPartitions hunit d μ F h₁ h₂ h₃ h₄ hP hPC
  let H₀ := c.homotopyOfTensorProductPartitions hunit d w (z false) hP hQ hoQ
  let H₁ := c.homotopyOfTensorProductCompactDifference hunit d (z false) (z true) hP hQ hR hoQ hoR (hz false true)
  let H₂ := c.homotopyOfTensorProductPartitions hunit d (z true) v hP hR hoR
  exact Relation.EqvGen.trans _ _ _ (.rel _ _ ⟨H₀⟩)
    (Relation.EqvGen.trans _ _ _ (.rel _ _ ⟨H₁⟩) (.rel _ _ ⟨H₂⟩))

end Bost.Analytic.KasparovCycle
