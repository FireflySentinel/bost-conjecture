module

public import Bost.KK.Graded.ProductWeightsFamily
public import Bost.KK.Graded.ProductWeightsFacts

@[expose] public noncomputable section

namespace Bost.Analytic.GradedKasparovCycle

open Bost.KK.Graded Bost.KK.Uniqueness Bost.Statement MeasureTheory MeasureTheory.Measure TopologicalSpace

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [PartialOrder C] [StarOrderedRing C]
  [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
  [β.PreservesStar] [γ.PreservesStar]
  (d : GradedKasparovCycle (CoefficientGrading.trivial α) κB)
  (c : GradedKasparovCycle κB κC)

local notation "M" => d.E.hilbert
local notation "H" => c.correspondence.tensorHilbert d.E.hilbert
local notation "E" => c.correspondence.tensorEquivariant d.E
local notation "D" => HilbertModule.adjointable (M)
local notation "L" => HilbertModule.adjointable (H)
local notation "amp" => c.correspondence.tensorAmpHom (M)
local notation "J" => HilbertModule.compactClosedStarIdeal (H)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "gradingConjugation" => GradedModuleData.gradeConjHom (d.tensorModuleGrading c)
local notation "σ" => d.moduleGrading.gradeConjHom
local notation "P" => amp d.operator
local notation "π" => fun a : A => amp (d.correspondence.repAdj a)

attribute [local instance] productSourceReal productTargetReal productSourceTower productTargetTower
  productQuotientReal productQuotientTower productTargetOrder productTargetStarOrder

local notation "φ" => productAmpReal d c
local notation "Γ" => productSourceGradeReal d

variable [SeparableSpace A] [SeparableSpace d.E.hilbert.V] [SeparableSpace (c.correspondence.tensorHilbert d.E.hilbert).V]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] [SeparableSpace A] [SeparableSpace d.E.hilbert.V] [SeparableSpace (c.correspondence.tensorHilbert d.E.hilbert).V] in
theorem exists_evenProductPartition (Q m n : L)
    (hOdd : (gradingConjugation) Q=-Q) (hm : 0≤ m) (hn : 0≤ n) (hOne : m+n=1)
    (hEq : ∀ g, (E).translate g m-m ∈ (H).compactIdeal ∧ (E).translate g n-n ∈ (H).compactIdeal)
    (hA : ∀ S : D, S.val ∈ (M).compactOperators → m*amp S ∈ (H).compactIdeal)
    (hB : ∀ z ∈ productDefects (E) (φ) Q d.operator d.correspondence.repAdj, n*z ∈ (H).compactIdeal)
    (hCP : n*P-P*n ∈ (H).compactIdeal) (hCQ : n*Q-Q*n ∈ (H).compactIdeal)
    (hCπ : ∀ a, n*(π) a-(π) a*n ∈ (H).compactIdeal) :
    ∃ w : gradedProductPartition d c Q,
      w.m=evenPart (gradingConjugation) m ∧ w.n=evenPart (gradingConjugation) n := by
  obtain ⟨w,hwM,hwN⟩ := evenPartition (E).conjugationStarAlgHom (q) (gradingConjugation)
    (d.tensorModuleGrading c).calkinGrade (P) Q (π) (productAmplifiedCompacts d c)
    (d.tensorModuleGrading c).gradeConjHom_involutive (productGrade_quotient d c)
    (productGrade_conjugation d c) m n hm hn hOne
    (fun g => productQuotient_translate d c g m (hEq g).1)
    (fun g => productQuotient_translate d c g n (hEq g).2)
    (productQuotient_annihilate d c m hA) (productGrade_amplified d c) (productGrade_operator d c)
    hOdd (productGrade_representation d c) (productQuotient_commute d c n _ hCP)
    (productQuotient_commute d c n _ hCQ) (fun a => productQuotient_commute d c n _ (hCπ a))
    (productOperator_commutator d c) (productOperator_square d c) (productOperator_translate d c)
    (fun a => productQuotient_defect d c Q n hB _ (Or.inr (Set.mem_range_self a)))
    (productQuotient_defect d c Q n hB _ (Or.inl (Or.inl (Set.mem_insert _ _))))
    (productQuotient_defect d c Q n hB _ (Or.inl (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    (fun g => productQuotient_defect d c Q n hB _ (Or.inl (Or.inr (Set.mem_range_self g))))
  exact ⟨w,hwM,hwN⟩

end Bost.Analytic.GradedKasparovCycle
