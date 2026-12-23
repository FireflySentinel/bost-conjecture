module

public import Bost.KK.Graded.ProductWeightsFamily
public import Bost.Analytic.GradedKasparovProduct
public import Bost.KK.Existence.ProductConnectionAlgebra

@[expose] public noncomputable section

namespace Bost.Analytic

open Bost.KK.Graded Bost.KK.Uniqueness Bost.KK.RealCStar Bost.Statement MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap

namespace GradedKasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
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
local notation "Et" => c.correspondence.tensorEquivariant d.E
local notation "L" => HilbertModule.adjointable (H)
local notation "amp" => c.correspondence.tensorAmpHom (M)
local notation "J" => HilbertModule.compactClosedStarIdeal (H)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "T" => c.correspondence.generalTensorCreation (M)
local notation "grade" => GradedModuleData.gradeConjHom (d.tensorModuleGrading c)
local notation "P" => amp d.operator
local notation "π" => fun a : A => amp (d.correspondence.repAdj a)
local notation "rep" => c.correspondence.tensorRepresentation d.correspondence
local notation "j" => d.tensorModuleGrading c

local instance productCycleOrder : PartialOrder L := CStarAlgebra.spectralOrder _
local instance productCycleStarOrder : StarOrderedRing L := CStarAlgebra.spectralOrderedRing _

variable (Q : (HilbertModule.adjointable (c.correspondence.tensorHilbert d.E.hilbert))) (w : gradedProductPartition d c Q)

omit [IsTopologicalGroup G] [PartialOrder C] [StarOrderedRing C] in
theorem productPartition_repGrade (a : A) : (grade) ((π) a)=(π) a := by
  exact (tensorGradeConj_amp d c (d.correspondence.repAdj a)).trans
    (congrArg (amp) (d.gradeConj_repAdj a))

omit [IsTopologicalGroup G] [PartialOrder C] [StarOrderedRing C] in
theorem productPartition_ampOdd : (grade) (P)=-(P) := by
  change (d.tensorModuleGrading c).gradeConj (amp d.operator)=_
  rw [tensorGradeConj_amp,d.gradeConj_operator,map_neg]

omit [IsTopologicalGroup G] [PartialOrder C] [StarOrderedRing C] in
theorem productPartition_connection (hd : star d.operator=d.operator) (hQ : star Q=Q)
    (hConn : c.GeneralTensorConnection d Q) [SeparableSpace (M).V] :
    c.GeneralTensorConnection d w.operator := by
  have hP : IsSelfAdjoint (P) := by
    change star (amp d.operator)=amp d.operator
    rw [← map_star,hd]
  have hQ' : IsSelfAdjoint Q := hQ
  have hK (S : (M).adjointable) (hS : S.val ∈ (M).compactOperators) :
      (w.operator-Q).val.comp (amp S).val ∈ (H).compactOperators := by
    have hm := (J).quotientStarHom_nonneg w.m_nonneg
    have hn := (J).quotientStarHom_nonneg w.n_nonneg
    have hsum : (q) w.m+(q) w.n=1 := by rw [← map_add,w.sum_eq_one,map_one]
    have hh := Bost.KK.Existence.kasparovProductOperator_connection hm hn hsum w.m_first w.n_second
      (w.m_amplifiedCompact (amp S) ⟨S,hS,rfl⟩)
    apply ((H).mem_compactIdeal ((w.operator-Q)*amp S)).mp
    apply (J).quotientStarHom_eq_zero.mp
    rw [map_mul,map_sub,w.operator_quotient hP hQ']
    exact hh
  intro x
  have hk := c.tensorMixedCompact_creation_of_amplifiedCompacts (M) (w.operator-Q).val hK x
  have h := (N).mixedCompactOperators (H) |>.add_mem hk (hConn x)
  change w.operator.val.comp (T x)-(T (d.grading x)).comp c.operator.val ∈ (N).mixedCompactOperators (H)
  convert h using 1
  rw [show (w.operator-Q).val=w.operator.val-Q.val from rfl,sub_comp]
  abel

omit [IsTopologicalGroup G] [PartialOrder C] [StarOrderedRing C] in
theorem productPartition_positive (hd : star d.operator=d.operator) (hQ : star Q=Q) (a : A) :
    ∃ k ∈ (H).compactOperators,
      KasparovCycle.IsPositiveOperator («M» := H)
        ((rep) a*((P).val*w.operator.val+w.operator.val*(P).val)*(rep) (star a)+k) := by
  have hP : IsSelfAdjoint (P) := by
    change star (amp d.operator)=_
    rw [← map_star,hd]
  let S := (π) a*((P)*w.operator+w.operator*(P))*(π) (star a)
  have hStar : star ((π) (star a))=(π) a := by
    rw [← map_star,d.correspondence.repAdj_star,star_star]
  have hS : 0 ≤ (q) S := by
    have h := w.operator_quotient_positive hP hQ (star a)
    rw [hStar] at h
    exact h
  obtain ⟨b,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS
  obtain ⟨u,hu⟩ := (J).quotientMap_surjective b
  let U := star u*u
  have hU : (q) U=(q) S := by
    rw [show U=star u*u from rfl,map_mul,map_star,show (q) u=b from hu,← hb]
  have hK : (U-S).val ∈ (H).compactOperators :=
    ((H).mem_compactIdeal _).mp ((J).quotientStarHom_eq_zero.mp (by rw [map_sub,hU,sub_self]))
  refine ⟨(U-S).val,hK,?_⟩
  have he : (rep) a*((P).val*w.operator.val+w.operator.val*(P).val)*(rep) (star a)+(U-S).val=U.val := by
    change S.val+(U-S).val=U.val
    rw [show (U-S).val=U.val-S.val from rfl]
    abel
  rw [he]
  intro x
  have hUpos : IsPos U := ⟨u,rfl⟩
  exact (adjointable_isPos_iff_inner (H) U hUpos.star_eq).mp hUpos x

def productCycleOfPartition (hd : star d.operator=d.operator) (hQ : star Q=Q)
    (hOdd : (grade) Q=-Q) (hCont : Continuous fun g : G => (Et).translate g w.operator) :
    GradedKasparovCycle (CoefficientGrading.trivial α) κC where
  E := Et
  countablyGenerated := c.correspondence.tensor_countablyGenerated (M) d.countablyGenerated
  grading := (j).grading
  grading_square := (j).grading_square
  grading_right := (j).grading_right
  grading_inner := (j).grading_inner
  grading_equivariant := (j).grading_equivariant
  representation := rep
  representation_star := c.correspondence.tensorRepresentation_star d.correspondence
  representation_bound := c.correspondence.tensorRepresentation_bound d.correspondence
  representation_grade a x := by
    have h := productPartition_repGrade d c a
    refine ((j).grade_action_of_eigen ((π) a) 1 ((show (j).gradeConj ((π) a)=(π) a from h).trans (one_smul ℂ _).symm) x).trans ?_
    rw [one_smul]
    rfl
  representation_equivariant := c.correspondence.tensorRepresentation_equivariant d.correspondence
  operator := w.operator
  operator_odd x := by
    have h := w.operator_odd (productPartition_ampOdd d c) hOdd
    have h' : (j).gradeConj w.operator=(-1:ℂ) • w.operator := by
      exact (show (j).gradeConj w.operator= -w.operator from h).trans (by rw [neg_smul,one_smul])
    simpa only [neg_smul,one_smul] using (j).grade_action_of_eigen w.operator (-1) h' x
  compact_commutator a := by
    have hP : IsSelfAdjoint (P) := by
      change star (amp d.operator)=_
      rw [← map_star,hd]
    exact ((H).mem_compactIdeal _).mp ((J).quotientStarHom_eq_zero.mp
      (w.operator_quotient_commutator hP hQ a))
  compact_square a := by
    have hP : IsSelfAdjoint (P) := by
      change star (amp d.operator)=_
      rw [← map_star,hd]
    exact ((H).mem_compactIdeal _).mp ((J).quotientStarHom_eq_zero.mp
      (w.operator_quotient_square hP hQ a))
  compact_adjoint a := by rw [w.operator_selfAdjoint.star_eq,sub_self,zero_mul]; exact (H).compactOperators.zero_mem
  compact_equivariance g a := by
    have hP : IsSelfAdjoint (P) := by
      change star (amp d.operator)=_
      rw [← map_star,hd]
    exact ((H).mem_compactIdeal _).mp ((J).quotientStarHom_eq_zero.mp
      (w.operator_quotient_equivariance hP hQ g (familyCalkinTranslate (Et) g) (fun _ => rfl) a))
  continuous_domain := d.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := by
    let : d.E.StronglyContinuous := d.continuous_module
    let : c.E.StronglyContinuous := c.continuous_module
    infer_instance
  continuous_equivariance_defect a :=
    ((continuous_subtype_val.comp hCont).sub continuous_const).mul continuous_const

end GradedKasparovCycle

end Bost.Analytic
