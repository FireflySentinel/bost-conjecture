module

public import Bost.LocallyCompact.InternalTensorProductOfPartition
public import Bost.Analytic.KasparovLocalizedPerturbation
public import Bost.Analytic.KasparovHomotopy
public import Bost.Analytic.KasparovPathPointwiseOrder

@[expose] public section

noncomputable section
open scoped CStarAlgebra unitInterval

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
local notation "P" => c.completedAmplificationHom hunit (M) d.operator
local notation "J" => HilbertModule.compactClosedStarIdeal (T)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)

local instance tensorCompactDifferenceOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance tensorCompactDifferenceStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _
local instance tensorCompactDifferencePathStarOrder : StarOrderedRing C(I,C) := pathCoefficientsPointwiseStarOrdered


omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem compact_tensorProductOperator_sub {Q R : D} (w : InternalTensorProductPartition c hunit d Q)
    (v : InternalTensorProductPartition c hunit d R)
    (hP : IsSelfAdjoint d.operator) (hQ : IsSelfAdjoint Q) (hR : IsSelfAdjoint R)
    (hm : w.m=v.m) (hn : w.n=v.n) (h : (q) w.n*((q) R-(q) Q)=0) :
    (GradedCalkinProductPartition.operator v-GradedCalkinProductPartition.operator w) ∈ (T).compactIdeal := by
  have hP' : IsSelfAdjoint (P) := hP.map (c.completedAmplificationHom hunit (M))
  have hS := sqrt_mul_eq_zero_of_mul_eq_zero
    (starAlgHom_preserves_nonneg (q) w.n_nonneg) h
  apply (J).quotientStarHom_eq_zero.mp
  rw [map_sub,GradedCalkinProductPartition.operator_quotient v hP' hR,
    GradedCalkinProductPartition.operator_quotient w hP' hQ,← hm,← hn,kasparovProductOperator,
    kasparovProductOperator,add_sub_add_left_eq_sub,← mul_sub]
  exact hS

def homotopyOfTensorProductCompactDifference {Q R : D} (w : InternalTensorProductPartition c hunit d Q)
    (v : InternalTensorProductPartition c hunit d R)
    (hP : IsSelfAdjoint d.operator) (hQ : IsSelfAdjoint Q) (hR : IsSelfAdjoint R)
    (hoQ : (Γ)*Q=-(Q*(Γ))) (hoR : (Γ)*R=-(R*(Γ)))
    (h : (GradedCalkinProductPartition.operator v-GradedCalkinProductPartition.operator w) ∈ (T).compactIdeal) :
    KasparovHomotopy (InternalTensorProductPartition.cycleOfProductPartition c hunit d w hP hQ hoQ)
      (InternalTensorProductPartition.cycleOfProductPartition c hunit d v hP hR hoR) := by
  let c₀ := InternalTensorProductPartition.cycleOfProductPartition c hunit d w hP hQ hoQ
  let c₁ := InternalTensorProductPartition.cycleOfProductPartition c hunit d v hP hR hoR
  let F₀ : D := c₀.operator
  let F₁ : D := c₁.operator
  let G₀ : D := c₀.grading
  let S : D := F₁-F₀
  let S₀ : c₀.E.hilbert.adjointable := S
  have hOdd : G₀*S=-(S*G₀) := by
    have h₀ : G₀*F₀=-(F₀*G₀) := c₀.operator_odd
    have h₁ : G₀*F₁=-(F₁*G₀) := c₁.operator_odd
    dsimp only [S]
    rw [mul_sub,sub_mul,h₀,h₁,neg_sub]
    abel
  have hC : S₀ ∈ c₀.E.hilbert.compactIdeal := h
  have hL (a : A) : c₀.representation a*S₀.val ∈ c₀.E.hilbert.compactOperators :=
    (c₀.E.hilbert.mem_compactIdeal _).1
      (c₀.E.hilbert.compactIdeal.mul_mem_left (c₀.adjointableRepresentation a) _ hC)
  have hR' (a : A) : S₀.val*c₀.representation a ∈ c₀.E.hilbert.compactOperators :=
    (c₀.E.hilbert.mem_compactIdeal _).1
      (c₀.E.hilbert.compactIdeal.mul_mem_right _ (c₀.adjointableRepresentation a) hC)
  let z : c₀.Operator := ⟨c₀.operator+S₀,c₀.admissibleOperator_add_locallyCompact S₀ hOdd hL hR'⟩
  let p : Path c₀.operatorPoint z := c₀.locallyCompactPerturbationPath S₀ hOdd hL hR'
  have hz : z.val=c₁.operator := by
    change F₀+(F₁-F₀)=F₁
    abel
  have hEnd : c₀.ofOperator z=c₁ := by
    let z₁ : c₀.Operator := ⟨c₁.operator,c₁.operator_odd,c₁.compact_commutator,c₁.compact_square,
      c₁.compact_adjoint,c₁.compact_equivariance⟩
    rw [show z=z₁ from Subtype.ext hz]
    rfl
  have H := c₀.homotopyOfOperatorPath p
  rw [KasparovCycle.ofOperator_operatorPoint,hEnd] at H
  exact H

end Bost.Analytic.KasparovCycle
