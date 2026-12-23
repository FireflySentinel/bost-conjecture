module

public import Bost.Analytic.ClosedStarIdealQuotient
public import Bost.Analytic.GradedCalkinProductPartition
public import Bost.LocallyCompact.HaarConnectionTechnicalIdeal
public import Bost.Analytic.KasparovCompactIdeal
public import Bost.Analytic.InternalTensorConnectionDefects
public import Bost.LocallyCompact.InternalTensorCycleCarrier
public import Bost.LocallyCompact.NormContinuousEndomorphisms

@[expose] public section

noncomputable section
open scoped CStarAlgebra

namespace Bost.Analytic.KasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalCStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    (c : KasparovCycle β γ) (hunit : c.representation 1 = 1) (d : KasparovCycle α β)

local notation "M" => d.E.hilbert
local notation "E" => c.equivariantInternalTensor hunit d.E
local notation "T" => c.internalTensorHilbertModule hunit (M)
local notation "D" => HilbertModule.adjointable (T)
local notation "Γ" => c.internalTensorGrading hunit (M) d.grading
local notation "π" => c.internalTensorRepresentation hunit d
local notation "P" => c.completedAmplificationHom hunit (M) d.operator
local notation "J" => HilbertModule.compactClosedStarIdeal (T)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)

local instance tensorAdjointableOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance tensorAdjointableStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _


abbrev InternalTensorProductPartition (Q : D) :=
  GradedCalkinProductPartition (fun (g : G) (x : D) => c.tensorConjugation hunit d g x) (q) (Γ) (P) Q
    ((π) : A → D) {x | ∃ k : (M).adjointable, k.val ∈ (M).compactOperators ∧
      c.completedAmplificationHom hunit (M) k=x}

variable {Q : (c.internalTensorHilbertModule hunit d.E.hilbert).adjointable}
    (w : InternalTensorProductPartition c hunit d Q)

local notation "R" => GradedCalkinProductPartition.rawOperator w
local notation "F" => GradedCalkinProductPartition.operator w

abbrev InternalTensorProductPartition.partitionProductOperator : D := (F)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem amplifiedFirst_selfAdjoint (hP : IsSelfAdjoint d.operator) : IsSelfAdjoint (P) :=
  hP.map (c.completedAmplificationHom hunit (M))

def InternalTensorProductPartition.cycleOfProductPartition (hP : IsSelfAdjoint d.operator) (hQ : IsSelfAdjoint Q)
    (hOdd : (Γ)*Q = -(Q*(Γ))) : KasparovCycle α γ := by
  have hP' := amplifiedFirst_selfAdjoint c hunit d hP
  have hΓ : IsSelfAdjoint (Γ) := c.internalTensorGrading_star hunit (M) d.grading d.grading_star
  refine c.cycleOnInternalTensor hunit d (F) (GradedCalkinProductPartition.operator_selfAdjoint w)
    (GradedCalkinProductPartition.operator_odd w hΓ (c.internalTensorFirstOperator_odd hunit d) hOdd)
    (fun a => ?_) (fun a => ?_) (fun g a => ?_)
  · exact ((T).mem_compactIdeal _).mp ((J).quotientStarHom_eq_zero.mp
      (GradedCalkinProductPartition.operator_quotient_commutator w hP' hQ a))
  · exact ((T).mem_compactIdeal _).mp ((J).quotientStarHom_eq_zero.mp
      (GradedCalkinProductPartition.operator_quotient_square w hP' hQ a))
  · exact ((T).mem_compactIdeal _).mp ((J).quotientStarHom_eq_zero.mp
      (GradedCalkinProductPartition.operator_quotient_equivariance w hP' hQ g
        (c.tensorConnectionCalkinTranslate hunit d g) (c.tensorConnectionCalkinTranslate_apply hunit d g) a))

theorem InternalTensorProductPartition.cycleOfProductPartition_positive (hP : IsSelfAdjoint d.operator) (hQ : IsSelfAdjoint Q)
    (a : A) : 0 ≤ (q) (star ((π) a)*((P)*(F)+(F)*(P))*((π) a)) :=
  GradedCalkinProductPartition.operator_quotient_positive w (amplifiedFirst_selfAdjoint c hunit d hP) hQ a

theorem InternalTensorProductPartition.partitionProductOperator_connection [TopologicalSpace.SeparableSpace (M).V]
    (hP : IsSelfAdjoint d.operator) (hQ : IsSelfAdjoint Q)
    (hConn : ∀ x, Q.val.comp (show c.E.hilbert.V →L[ℂ] (T).V from c.tensorCreation hunit (M) x) -
      (show c.E.hilbert.V →L[ℂ] (T).V from c.tensorCreation hunit (M) (d.grading.val x)).comp c.operator.val ∈
        c.E.hilbert.mixedCompactOperators (T)) (x : (M).V) :
    (F).val.comp (show c.E.hilbert.V →L[ℂ] (T).V from c.tensorCreation hunit (M) x) -
      (show c.E.hilbert.V →L[ℂ] (T).V from c.tensorCreation hunit (M) (d.grading.val x)).comp c.operator.val ∈
        c.E.hilbert.mixedCompactOperators (T) := by
  let N := c.E.hilbert
  let col (y : (M).V) : N.V →L[ℂ] (T).V := c.tensorCreation hunit (M) y
  let r := CFC.sqrt w.m
  let s := CFC.sqrt w.n
  let I := N.mixedCompactOperators (T)
  let amp := c.completedAmplificationHom hunit (M)
  have hqSum : (q) w.m + (q) w.n = 1 := by rw [← map_add,w.sum_eq_one,map_one]
  have hr (y : (M).V) : r.val.comp (col y) ∈ I := by
    apply c.mixedCompact_creation_of_amplifiedCompacts hunit (M)
    intro K hK
    change (r*amp K).val ∈ (T).compactOperators
    apply ((T).mem_compactIdeal _).mp
    apply (J).quotientStarHom_eq_zero.mp
    rw [map_mul,starAlgHom_map_sqrt (q) w.m_nonneg]
    exact sqrt_mul_eq_zero_of_mul_eq_zero (starAlgHom_preserves_nonneg (q) w.m_nonneg)
      (w.m_amplifiedCompact (amp K) ⟨K,hK,rfl⟩)
  have hs (y : (M).V) : (s-1).val.comp (col y) ∈ I := by
    apply c.mixedCompact_creation_of_amplifiedCompacts hunit (M)
    intro K hK
    change ((s-1)*amp K).val ∈ (T).compactOperators
    apply ((T).mem_compactIdeal _).mp
    apply (J).quotientStarHom_eq_zero.mp
    rw [map_mul,map_sub,map_one,starAlgHom_map_sqrt (q) w.n_nonneg]
    have h : ((q) w.n - 1) * (q) (amp K) = 0 := by
      rw [← hqSum,show (q) w.n - ((q) w.m + (q) w.n) = -((q) w.m) by abel,
        neg_mul,w.m_amplifiedCompact (amp K) ⟨K,hK,rfl⟩,neg_zero]
    exact sqrt_sub_one_mul_eq_zero_of_sub_one_mul_eq_zero (starAlgHom_preserves_nonneg (q) w.n_nonneg) h
  let u := col (d.grading.val x)
  let V := c.operator.val
  have hPcol : (P).val.comp (col x)=col (d.operator.val x) := by
    apply ContinuousLinearMap.ext
    exact c.completedAmplificationOn_creation hunit (M) d.operator x
  have hMid : s.val.comp (Q.val.comp (col x)-u.comp V) ∈ I :=
    N.adjointable_postcomp_mixedCompact (T) s (hConn x)
  have hRight : ((s-1).val.comp u).comp V ∈ I :=
    N.adjointable_precomp_mixedCompact (T) c.operator (hs (d.grading.val x))
  have hRaw : (R).val.comp (col x)-u.comp V ∈ I := by
    have hEq : (R).val.comp (col x)-u.comp V =
        r.val.comp (col (d.operator.val x)) +
          s.val.comp (Q.val.comp (col x)-u.comp V) +
          ((s-1).val.comp u).comp V := by
      change (r.val.comp ((P).val)+s.val.comp Q.val).comp (col x)-u.comp V =
        _ + _ + (((s.val-1).comp u).comp V)
      simp only [ContinuousLinearMap.add_comp,ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.comp_assoc,ContinuousLinearMap.one_def,ContinuousLinearMap.id_comp,hPcol]
      abel
    rw [hEq]
    exact I.add_mem (I.add_mem (hr (d.operator.val x)) hMid) hRight
  have hDiff : ((F)-(R)).val ∈ (T).compactOperators := by
    apply ((T).mem_compactIdeal _).mp
    exact (J).quotientStarHom_eq_zero.mp (by rw [map_sub,GradedCalkinProductPartition.operator_quotient_eq_raw w (amplifiedFirst_selfAdjoint c hunit d hP) hQ,sub_self])
  have hExtra : ((F)-(R)).val.comp (col x) ∈ I := N.compact_comp_mem_mixedCompact (T) (col x)
    (c.tensorCreationAdjoint hunit (M) x) (c.tensorCreation_pairing hunit (M) x) hDiff
  change (F).val.comp (col x)-u.comp V ∈ I
  have hEq : (F).val.comp (col x)-u.comp V =
      ((F)-(R)).val.comp (col x)+((R).val.comp (col x)-u.comp V) := by
    change _ = ((F).val-(R).val).comp (col x)+_
    rw [ContinuousLinearMap.sub_comp]
    abel
  rw [hEq]
  exact I.add_mem hExtra hRaw

end Bost.Analytic.KasparovCycle
