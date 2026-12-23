module

public import Bost.LocallyCompact.HaarConnectionCompactLocalization

@[expose] public section

noncomputable section

namespace Bost.Analytic.KasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalCStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    (c : KasparovCycle β γ) (hunit : c.representation 1=1) (d : KasparovCycle α β)

local notation "M" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit (M)
local notation "D" => HilbertModule.adjointable (T)
local notation "amp" => c.completedAmplificationHom hunit (M)
local notation "τ" => c.tensorConjugation hunit d


omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem compact_connectionDifference_after_amplification (Q R : D)
    (hQ : c.IsTensorConnection hunit d Q) (hR : c.IsTensorConnection hunit d R)
    (S : (M).adjointable) (hS : S.val ∈ (M).compactOperators) :
    (Q-R)*(amp) S ∈ (T).compactIdeal := by
  apply ((T).mem_compactIdeal _).2
  change (Q-R).val.comp (((amp) S).val) ∈ (T).compactOperators
  refine c.compact_after_amplification_of_creation hunit (M) (Q-R).val (fun x => ?_) S hS
  let j : (N).V →L[ℂ] (T).V := c.tensorCreation hunit (M) x
  let k : (N).V →L[ℂ] (T).V := c.tensorCreation hunit (M) (d.grading.val x)
  change (Q.val-R.val).comp j ∈ (N).mixedCompactOperators (T)
  rw [ContinuousLinearMap.sub_comp,show Q.val.comp j-R.val.comp j =
    (Q.val.comp j-k.comp c.operator.val)-(R.val.comp j-k.comp c.operator.val) by abel]
  exact ((N).mixedCompactOperators (T)).sub_mem (hQ x) (hR x)

theorem compact_translatedConnectionDifference_after_amplification (Q R : D)
    (hQ : c.IsTensorConnection hunit d Q) (hR : c.IsTensorConnection hunit d R)
    (g h : G) (S : (M).adjointable) (hS : S.val ∈ (M).compactOperators) :
    ((τ) g Q-(τ) h R)*(amp) S ∈ (T).compactIdeal := by
  have h₁ : ((τ) g Q-Q)*(amp) S ∈ (T).compactIdeal :=
    ((T).mem_compactIdeal _).2 (c.compact_connectionEquivariance_after_amplification hunit d Q hQ g S hS)
  have h₂ := c.compact_connectionDifference_after_amplification hunit d Q R hQ hR S hS
  have h₃ : ((τ) h R-R)*(amp) S ∈ (T).compactIdeal :=
    ((T).mem_compactIdeal _).2 (c.compact_connectionEquivariance_after_amplification hunit d R hR h S hS)
  rw [show ((τ) g Q-(τ) h R)*(amp) S =
    (((τ) g Q-Q)*(amp) S+(Q-R)*(amp) S)-((τ) h R-R)*(amp) S by noncomm_ring]
  exact (T).compactIdeal.sub_mem ((T).compactIdeal.add_mem h₁ h₂) h₃

end Bost.Analytic.KasparovCycle
