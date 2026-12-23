module

public import Bost.LocallyCompact.InternalTensorProductOfPartition
public import Bost.Analytic.GradedCalkinPartitionHomotopy
public import Bost.Analytic.KasparovHomotopy
public import Bost.Analytic.KasparovPathPointwiseOrder

@[expose] public section

noncomputable section
open scoped unitInterval CStarAlgebra

namespace Bost.Analytic.KasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalCStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    (c : KasparovCycle β γ) (hunit : c.representation 1=1) (d : KasparovCycle α β)

local notation "M" => d.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit (M)
local notation "D" => HilbertModule.adjointable (T)
local notation "Γ" => c.internalTensorGrading hunit (M) d.grading

local instance tensorHomotopyAdjointableOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance tensorHomotopyAdjointableStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _
local instance tensorHomotopyPathStarOrder : StarOrderedRing C(I,C) := pathCoefficientsPointwiseStarOrdered


def homotopyOfTensorProductPartitions {Q : D} (w v : InternalTensorProductPartition c hunit d Q)
    (hP : IsSelfAdjoint d.operator) (hQ : IsSelfAdjoint Q) (hOdd : (Γ)*Q=-(Q*(Γ))) :
    KasparovHomotopy (InternalTensorProductPartition.cycleOfProductPartition c hunit d w hP hQ hOdd)
      (InternalTensorProductPartition.cycleOfProductPartition c hunit d v hP hQ hOdd) := by
  let F (p : InternalTensorProductPartition c hunit d Q) :=
    InternalTensorProductPartition.cycleOfProductPartition c hunit d p hP hQ hOdd
  let c₀ := F w
  let c₁ := F v
  let R (t : I) := F (GradedCalkinProductPartition.interpolate w v t)
  let z (t : I) : c₀.Operator := ⟨(R t).operator,
    (R t).operator_odd,(R t).compact_commutator,(R t).compact_square,(R t).compact_adjoint,(R t).compact_equivariance⟩
  have h₀ : z 0=c₀.operatorPoint := by
    apply Subtype.ext
    change (F (GradedCalkinProductPartition.interpolate w v 0)).operator=(F w).operator
    rw [GradedCalkinProductPartition.interpolate_start]
  let z₁ : c₀.Operator := ⟨c₁.operator,c₁.operator_odd,c₁.compact_commutator,c₁.compact_square,
    c₁.compact_adjoint,c₁.compact_equivariance⟩
  have h₁ : z 1=z₁ := by
    apply Subtype.ext
    change (F (GradedCalkinProductPartition.interpolate w v 1)).operator=(F v).operator
    rw [GradedCalkinProductPartition.interpolate_finish]
  let p : Path c₀.operatorPoint z₁ := ⟨⟨z,
    (GradedCalkinProductPartition.continuous_interpolationOperator w v).subtype_mk _⟩,h₀,h₁⟩
  have hEnd : c₀.ofOperator z₁=c₁ := rfl
  have h := c₀.homotopyOfOperatorPath p
  rw [KasparovCycle.ofOperator_operatorPoint,hEnd] at h
  exact h

end Bost.Analytic.KasparovCycle
