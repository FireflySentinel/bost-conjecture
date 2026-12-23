module

public import Bost.KK.Graded.ProductWeightsPartition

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
  (μ : Measure G) [IsHaarMeasure μ]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] [SeparableSpace A] [SeparableSpace d.E.hilbert.V] [SeparableSpace (c.correspondence.tensorHilbert d.E.hilbert).V] in
theorem gradedProductPartitionOfWeights (Q m n : L)
    (hOdd : (gradingConjugation) Q=-Q) (hm : 0≤ m) (hn : 0≤ n) (hOne : m+n=1)
    (hmC : Continuous fun g : G => (E).translate g m)
    (hnC : Continuous fun g : G => (E).translate g n)
    (hEq : ∀ g, (E).translate g m-m ∈ (H).compactIdeal ∧ (E).translate g n-n ∈ (H).compactIdeal)
    (hA : ∀ S : D, S.val ∈ (M).compactOperators → m*amp S ∈ (H).compactIdeal)
    (hB : ∀ z ∈ productDefects (E) (φ) Q d.operator d.correspondence.repAdj, n*z ∈ (H).compactIdeal)
    (hCP : n*P-P*n ∈ (H).compactIdeal) (hCQ : n*Q-Q*n ∈ (H).compactIdeal)
    (hCπ : ∀ a, n*(π) a-(π) a*n ∈ (H).compactIdeal) :
    ∃ w : gradedProductPartition d c Q, w.n=evenPart (gradingConjugation) n ∧
      Continuous (fun g : G => (E).translate g w.m) ∧
      Continuous (fun g : G => (E).translate g w.n) := by
  obtain ⟨w,hwM,hwN⟩ := exists_evenProductPartition d c Q m n hOdd hm hn hOne hEq hA hB hCP hCQ hCπ
  have hEven (x : L) (hx : Continuous fun g : G => (E).translate g x) :
      Continuous fun g : G => (E).translate g (evenPart (gradingConjugation) x) := by
    refine ((hx.add ((d.tensorModuleGrading c).gradeConjHom_continuous.comp hx)).const_smul
      (1/2:ℂ)).congr fun g => ?_
    change (1/2:ℂ) • ((E).translate g x+(gradingConjugation) ((E).translate g x))=
      (E).conjugationStarAlgHom g (evenPart (gradingConjugation) x)
    rw [evenPart,map_smul,map_add]
    exact congrArg (fun y => (1/2:ℂ) • ((E).translate g x+y))
      ((d.tensorModuleGrading c).gradeConj_translate g x).symm
  have h₁ : Continuous fun g : G => (E).translate g w.m := by
    rw [hwM]
    exact hEven m hmC
  have h₂ : Continuous fun g : G => (E).translate g w.n := by
    rw [hwN]
    exact hEven n hnC
  exact ⟨w,hwN,h₁,h₂⟩

omit [T2Space G] in
include μ in
theorem exists_gradedProductPartition (Q : L)
    (hd : star d.operator=d.operator) (hc : star c.operator=c.operator)
    (hP : Continuous fun g : G => d.E.translate g d.operator)
    (hQ : star Q=Q) (hQC : Continuous fun g : G => (E).translate g Q)
    (hOdd : (gradingConjugation) Q=-Q) (hConn : c.GeneralTensorConnection d Q) :
    ∃ w : gradedProductPartition d c Q,
      Continuous (fun g : G => (E).translate g w.m) ∧
      Continuous (fun g : G => (E).translate g w.n) := by
  obtain ⟨m,n,hm,hn,hOne,hmC,hnC,hEq,hA,hB,hCP,hCQ,hCπ⟩ :=
    exists_gradedProductWeights d c μ Q hd hc hP hQ hQC hConn
  obtain ⟨w,_,hwM,hwN⟩ :=
    gradedProductPartitionOfWeights d c Q m n hOdd hm hn hOne hmC hnC hEq hA hB hCP hCQ hCπ
  exact ⟨w,hwM,hwN⟩

end Bost.Analytic.GradedKasparovCycle
