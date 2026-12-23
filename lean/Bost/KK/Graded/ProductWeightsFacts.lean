module

public import Bost.KK.Graded.ProductWeightsBase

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



omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] in
theorem productGrade_quotient (x : L) : (q) ((gradingConjugation) x)=
    (d.tensorModuleGrading c).calkinGrade ((q) x) := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] in
theorem productGrade_conjugation (g : G) (x : L) :
    (E).conjugationStarAlgHom g ((gradingConjugation) x)=
      (gradingConjugation) ((E).conjugationStarAlgHom g x) :=
  (d.tensorModuleGrading c).gradeConj_translate g x

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] in
theorem productGrade_operator : (gradingConjugation) (P)=-(P) := by
  change (d.tensorModuleGrading c).gradeConj (amp d.operator)=_
  rw [tensorGradeConj_amp,d.gradeConj_operator,map_neg]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] in
theorem productGrade_representation (a : A) : (gradingConjugation) ((π) a)=(π) a := by
  change (d.tensorModuleGrading c).gradeConj (amp (d.correspondence.repAdj a))=_
  exact (tensorGradeConj_amp d c (d.correspondence.repAdj a)).trans
    (congrArg (amp) (d.gradeConj_repAdj a))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] in
theorem productGrade_amplified (x : L) (hx : x ∈ productAmplifiedCompacts d c) :
    (gradingConjugation) x∈productAmplifiedCompacts d c := by
  obtain ⟨S,hS,rfl⟩ := hx
  exact ⟨d.moduleGrading.gradeConj S,d.moduleGrading.gradeConj_mem_compact S hS,
    (tensorGradeConj_amp d c S).symm⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] [β.PreservesStar] [γ.PreservesStar] in
theorem productQuotient_annihilate (m : L)
    (hA : ∀ S : D, S.val ∈ (M).compactOperators → m*amp S ∈ (H).compactIdeal)
    (x : L) (hx : x ∈ productAmplifiedCompacts d c) : (q) m*(q) x=0 := by
  obtain ⟨S,hS,rfl⟩ := hx
  rw [← map_mul,(J).quotientStarHom_eq_zero]
  exact hA S hS

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] [β.PreservesStar] [γ.PreservesStar] in
theorem productQuotient_translate (g : G) (x : L) (hx : (E).translate g x-x ∈ (H).compactIdeal) :
    (q) ((E).conjugationStarAlgHom g x)=(q) x := by
  have h := (J).quotientStarHom_eq_zero.mpr hx
  exact sub_eq_zero.mp ((map_sub (q) _ _).symm.trans h)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] [β.PreservesStar] [γ.PreservesStar] in
theorem productQuotient_commute (n x : L) (hx : n*x-x*n ∈ (H).compactIdeal) :
    Commute ((q) n) ((q) x) := by
  have h := (J).quotientStarHom_eq_zero.mpr hx
  exact sub_eq_zero.mp (by simpa only [map_sub,map_mul] using h)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] [β.PreservesStar] [γ.PreservesStar] in
theorem productQuotient_defect (Q n : L)
    (hB : ∀ z ∈ productDefects (E) (φ) Q d.operator d.correspondence.repAdj, n*z ∈ (H).compactIdeal)
    (x : L) (hx : x ∈ productDefects (E) (φ) Q d.operator d.correspondence.repAdj) :
    (q) n*(q) x=0 := by
  rw [← map_mul,(J).quotientStarHom_eq_zero]
  exact hB x hx

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] [β.PreservesStar] [γ.PreservesStar] in
theorem productOperator_commutator (a : A) :
    ∃ k ∈ productAmplifiedCompacts d c, (P)*(π) a-(π) a*(P)=k := by
  let k := d.operator*d.correspondence.repAdj a-d.correspondence.repAdj a*d.operator
  refine ⟨amp k,⟨k,?_,rfl⟩,?_⟩
  · exact d.compact_commutator a
  · simp only [k,map_mul,map_sub]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] [β.PreservesStar] [γ.PreservesStar] in
theorem productOperator_square (a : A) :
    ∃ k ∈ productAmplifiedCompacts d c, ((P)*(P)-1)*(π) a=k := by
  let k := (d.operator*d.operator-1)*d.correspondence.repAdj a
  refine ⟨amp k,⟨k,d.compact_square a,rfl⟩,?_⟩
  simp only [k,map_mul,map_sub,map_one]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] [β.PreservesStar] [γ.PreservesStar] in
theorem productOperator_translate (g : G) (a : A) :
    ∃ k ∈ productAmplifiedCompacts d c, ((E).conjugationStarAlgHom g (P)-(P))*(π) a=k := by
  let k := (d.E.translate g d.operator-d.operator)*d.correspondence.repAdj a
  refine ⟨amp k,⟨k,d.compact_equivariance g a,rfl⟩,?_⟩
  change ((E).translate g (amp d.operator)-amp d.operator)*amp (d.correspondence.repAdj a)=amp k
  rw [c.correspondence.tensorAmp_translate d.correspondence]
  simp only [k,map_sub,map_mul]

end Bost.Analytic.GradedKasparovCycle
