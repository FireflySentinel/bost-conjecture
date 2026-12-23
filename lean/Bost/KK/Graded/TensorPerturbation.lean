module

public import Bost.KK.Graded.ConnectionSelection
public import Bost.KK.Graded.Smoothing
public import Bost.KK.Graded.ProductExistence
public import Bost.Analytic.HilbertModuleSeparable
public import Bost.KK.Graded.ProductWeights

@[expose] public noncomputable section

namespace Bost.Analytic.GradedKasparovCycle

open Bost.KK.Uniqueness Bost.Statement ContinuousLinearMap
open MeasureTheory MeasureTheory.Measure TopologicalSpace

universe w

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
    [β.PreservesStar] [γ.PreservesStar]
    (c : GradedKasparovCycle.{w,_,_,_} κB κC) (d : GradedKasparovCycle.{w,_,_,_} (CoefficientGrading.trivial α) κB)

local notation "M'" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "T" => c.correspondence.tensorHilbert (M')
local notation "col" => c.correspondence.generalTensorCreation (M')
local notation "amp" => c.correspondence.tensorAmpHom (M')
local notation "rep" => c.correspondence.tensorRepresentation d.correspondence

def gradedTensorMixedTerm (x y : (M').V) : (T).adjointable :=
  ⟨(col x).comp (c.operator.val.comp (c.correspondence.generalTensorCreationAdjoint (M') y)),
    (col y).comp ((star c.operator).val.comp (c.correspondence.generalTensorCreationAdjoint (M') x)), fun _ _ =>
      ((c.correspondence.generalTensorCreation_isAdjoint (M') x _ _).trans (((N).isAdjoint_star c.operator _ _).trans
        (c.generalTensorCreation_swapped (M') y _ _)))⟩

omit [PartialOrder C] [StarOrderedRing C] [β.PreservesStar] [γ.PreservesStar] in
theorem gradedTensorMixedTerm_star (hc : star c.operator=c.operator) (x y : (M').V) :
    star (c.gradedTensorMixedTerm d x y)=c.gradedTensorMixedTerm d y x := by
  apply Subtype.ext
  apply ((T).isAdjoint_star (c.gradedTensorMixedTerm d x y)).unique
  intro u v
  change (T).inner (col x (c.operator.val (c.correspondence.generalTensorCreationAdjoint (M') y u))) v =
    (T).inner u (col y (c.operator.val (c.correspondence.generalTensorCreationAdjoint (M') x v)))
  have he := (N).isAdjoint_star c.operator (c.correspondence.generalTensorCreationAdjoint (M') y u) (c.correspondence.generalTensorCreationAdjoint (M') x v)
  rw [hc] at he
  exact (c.correspondence.generalTensorCreation_isAdjoint (M') x _ _).trans (he.trans (c.generalTensorCreation_swapped (M') y _ _))

omit [PartialOrder C] [StarOrderedRing C] [β.PreservesStar] [γ.PreservesStar] in
theorem gradedTensorConnectionCompact (hc : star c.operator=c.operator) (F : (T).adjointable) (hf : star F=F)
    (hF : c.GeneralTensorConnection d F) (K : (M').adjointable) (hK : K.val ∈ (M').compactOperators) :
    (F*(amp) K-(amp) (d.moduleGrading.gradeConj K)*F).val ∈ (T).compactOperators := by
  let L := c.tensorAmpCLM (M')
  let R := d.moduleGrading.gradeConjHom.toAlgHom.toLinearMap.mkContinuous 1
    (fun S => (NonUnitalStarAlgHom.norm_apply_le d.moduleGrading.gradeConjHom S).trans_eq (one_mul _).symm)
  let H := ((ContinuousLinearMap.mul ℂ _ F.val).comp L)-((ContinuousLinearMap.mul ℂ _).flip F.val).comp (L.comp R)
  change H K ∈ (T).compactOperators
  refine (M').mapsTo_compact_of_adjointable (T) H (fun x y => ?_) hK
  let x' := d.grading x
  let y' := d.grading y
  have hy : d.grading y'=y := d.grading_square y
  have hRank (a b : (M').V) :
      d.moduleGrading.gradeConj ((M').adjointableRankOne a b) =
        (M').adjointableRankOne (d.grading a) (d.grading b) :=
    d.moduleGrading.gradeConj_rankOne a b
  have hA (a b : (M').V) : (F*(amp) ((M').adjointableRankOne a b)-c.gradedTensorMixedTerm d (d.grading a) b).val ∈ (T).compactOperators := by
    have h := (T).precomp_mixedCompact (N) (T) (c.correspondence.generalTensorCreationAdjoint (M') b) (col b)
      (c.generalTensorCreation_swapped (M') b) (hF a)
    have he : (F*(amp) ((M').adjointableRankOne a b)-c.gradedTensorMixedTerm d (d.grading a) b).val =
        (F.val.comp (col a)-(col (d.grading a)).comp c.operator.val).comp (c.correspondence.generalTensorCreationAdjoint (M') b) := by
      change F.val.comp (((amp) ((M').adjointableRankOne a b)).val)-(col (d.grading a)).comp
        (c.operator.val.comp (c.correspondence.generalTensorCreationAdjoint (M') b)) = _
      rw [c.correspondence.tensorAmpRankOne,sub_comp]
      simp only [ContinuousLinearMap.comp_assoc]
    rw [he]
    exact h
  have h₁ := hA x y
  have h₂ := star_val_mem_compact (T) (hA y' x')
  rw [star_sub,star_mul,← map_star,adjointableRankOne_star,hf,gradedTensorMixedTerm_star c d hc,hy] at h₂
  have hE : H ((M').adjointableRankOne x y)=
      (F*(amp) ((M').adjointableRankOne x y)-c.gradedTensorMixedTerm d x' y).val-
      ((amp) ((M').adjointableRankOne x' y')*F-c.gradedTensorMixedTerm d x' y).val := by
    change (F*(amp) ((M').adjointableRankOne x y)-(amp) (d.moduleGrading.gradeConj ((M').adjointableRankOne x y))*F).val=
      ((F*(amp) ((M').adjointableRankOne x y)-c.gradedTensorMixedTerm d x' y)-
        ((amp) ((M').adjointableRankOne x' y')*F-c.gradedTensorMixedTerm d x' y)).val
    apply congrArg Subtype.val
    rw [hRank]
    change F*(amp) ((M').adjointableRankOne x y)-(amp) ((M').adjointableRankOne x' y')*F = _
    abel
  rw [hE]
  exact (T).compactOperators.sub_mem h₁ h₂


omit [PartialOrder C] [StarOrderedRing C] [β.PreservesStar] [γ.PreservesStar] in
theorem gradedTensorLocalizedAnticommutator_perturb (hc : star c.operator=c.operator)
    (F : (T).adjointable) (hf : star F=F) (hF : c.GeneralTensorConnection d F)
    (hCom : ∀ a, (F.val*(rep) a-(rep) a*F.val) ∈ (T).compactOperators)
    (S R : (M').adjointable) (hOdd : d.moduleGrading.gradeConj (S-R)= -(S-R))
    (hK : ∀ a, ((S-R)*d.correspondence.repAdj a).val ∈ (M').compactOperators)
    (a : A) (hPos : ∃ k ∈ (T).compactOperators, KasparovCycle.IsPositiveOperator (M := (T))
      ((rep) a*(((amp) S).val*F.val+F.val*((amp) S).val)*(rep) (star a)+k)) :
    ∃ k ∈ (T).compactOperators, KasparovCycle.IsPositiveOperator (M := (T))
      ((rep) a*(((amp) R).val*F.val+F.val*((amp) R).val)*(rep) (star a)+k) := by
  obtain ⟨k,hk,hkpos⟩ := hPos
  let L := (S-R)*d.correspondence.repAdj (star a)
  have hLo : d.moduleGrading.gradeConj L= -L := by
    change d.moduleGrading.gradeConjHom ((S-R)*d.correspondence.repAdj (star a))= -L
    rw [map_mul,show d.moduleGrading.gradeConjHom (S-R)= -(S-R) from hOdd,
      show d.moduleGrading.gradeConjHom (d.correspondence.repAdj (star a)) =
        d.correspondence.repAdj (star a) from d.gradeConj_repAdj (star a),neg_mul]
  have hA := c.gradedTensorConnectionCompact d hc F hf hF L (hK (star a))
  rw [hLo,map_neg,neg_mul,sub_neg_eq_add] at hA
  let U := ((amp) (S-R)).val
  let π := (rep)
  let K := π a*(U*F.val+F.val*U)*π (star a)
  have hK' : K ∈ (T).compactOperators := by
    have hA' : F.val*((amp) L).val+((amp) L).val*F.val ∈ (T).compactOperators := hA
    have hAL : ((amp) L).val=U*π (star a) := congrArg Subtype.val (map_mul (amp) (S-R) (d.correspondence.repAdj (star a)))
    rw [hAL] at hA'
    have hE : K=π a*(F.val*(U*π (star a))+(U*π (star a))*F.val+U*(F.val*π (star a)-π (star a)*F.val)) := by
      dsimp only [K]
      noncomm_ring
    rw [hE]
    exact (T).adjointable_mul_mem_compact ((amp) (d.correspondence.repAdj a))
      ((T).compactOperators.add_mem hA' ((T).adjointable_mul_mem_compact ((amp) (S-R)) (hCom (star a))))
  have hEq : π a*(((amp) R).val*F.val+F.val*((amp) R).val)*π (star a)+(k+K)=
      π a*(((amp) S).val*F.val+F.val*((amp) S).val)*π (star a)+k := by
    have hS : U=((amp) S).val-((amp) R).val := congrArg Subtype.val (map_sub (amp) S R)
    dsimp only [K]
    rw [hS]
    noncomm_ring
  exact ⟨k+K,(T).compactOperators.add_mem hk hK',hEq.symm ▸ hkpos⟩

section ChangeInputs

set_option allowUnsafeReducibility true in
attribute [local reducible] gradedWithOperator productCycleOfPartition

local instance perturbationOrder (H : HilbertModule ℂ C) : PartialOrder H.adjointable :=
  CStarAlgebra.spectralOrder _
local instance perturbationStarOrder (H : HilbertModule ℂ C) : StarOrderedRing H.adjointable :=
  CStarAlgebra.spectralOrderedRing _

variable (F₁ : d.E.hilbert.adjointable) (F₂ : c.E.hilbert.adjointable)
    (hF₁ : d.GradedAdmissibleOperator F₁) (hF₂ : c.GradedAdmissibleOperator F₂)
    (hCC₁ : ∀ a, Continuous fun g : G => (d.E.translateMap g F₁.val-F₁.val)*d.representation a)
    (hCC₂ : ∀ a, Continuous fun g : G => (c.E.translateMap g F₂.val-F₂.val)*c.representation a)

local notation "dd" => d.gradedWithOperator F₁ hF₁ hCC₁
local notation "cc" => c.gradedWithOperator F₂ hF₂ hCC₂

local instance perturbationSeparable [SeparableSpace (M').V] : SeparableSpace (dd).E.hilbert.V :=
  inferInstanceAs (SeparableSpace (M').V)

omit [PartialOrder C] [StarOrderedRing C] in
theorem productCycleOfPartition_originalWitness [SeparableSpace (M').V]
    (hc : star c.operator=c.operator)
    (hLocal₁ : ∀ a, ((F₁-d.operator)*d.correspondence.repAdj a).val∈(M').compactOperators)
    (hLocal₂ : ∀ a, (c.correspondence.repAdj a*(F₂-c.operator)).val∈(N).compactOperators)
    (Q : (T).adjointable) (w : gradedProductPartition dd cc Q)
    (hdS : star F₁=F₁) (hQ : star Q=Q) (hOdd : (d.tensorModuleGrading c).gradeConj Q=-Q)
    (hCont : Continuous fun g : G => (c.correspondence.tensorEquivariant d.E).translate g w.operator)
    (hConn : (cc).GeneralTensorConnection dd Q) :
    GradedCycleProductWith κB d c (productCycleOfPartition dd cc Q w hdS hQ hOdd hCont) (col) := by
  let e := productCycleOfPartition dd cc Q w hdS hQ hOdd hCont
  have he := productCycleOfPartition_witness dd cc Q w hdS hQ hOdd hCont hConn
  have hKc (x : (M').V) : (col x).comp (F₂.val-c.operator.val) ∈ (N).mixedCompactOperators (T) :=
    c.generalTensorCreation_comp_localCompact (M') d.countablyGenerated _ hLocal₂ x
  have hConnOriginal : c.GeneralTensorConnection d w.operator := by
    intro x
    have h₁ := productPartition_connection dd cc Q w hdS hQ hConn x
    have he : w.operator.val.comp (col x)-(col (d.grading x)).comp c.operator.val =
        (w.operator.val.comp (col x)-(col (d.grading x)).comp F₂.val)+
          (col (d.grading x)).comp (F₂.val-c.operator.val) := by
      rw [comp_sub]
      abel
    rw [he]
    exact ((N).mixedCompactOperators (T)).add_mem h₁ (hKc _)
  have hPos (a : A) : ∃ k ∈ (T).compactOperators, KasparovCycle.IsPositiveOperator (M := (T))
      ((rep) a*(((amp) d.operator).val*w.operator.val+w.operator.val*((amp) d.operator).val)*(rep) (star a)+k) := by
    have hDiff : d.moduleGrading.gradeConj (F₁-d.operator)= -(F₁-d.operator) := by
      change d.moduleGrading.gradeConjHom (F₁-d.operator)=_
      rw [map_sub,show d.moduleGrading.gradeConjHom F₁= -F₁ from (dd).gradeConj_operator,
        show d.moduleGrading.gradeConjHom d.operator= -d.operator from d.gradeConj_operator,neg_sub_neg,neg_sub]
    exact c.gradedTensorLocalizedAnticommutator_perturb d hc w.operator w.operator_selfAdjoint.star_eq
      hConnOriginal e.compact_commutator F₁ d.operator hDiff
      hLocal₁ a (productPartition_positive dd cc Q w hdS hQ a)
  refine ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,
    he.2.2.2.2.1,?_,amp d.operator,c.correspondence.tensorAmpHom_creation (M') d.operator,hPos⟩
  intro x
  have h := hConnOriginal (d.grading x)
  change w.operator.val.comp (col (d.grading x))-(col (d.grading (d.grading x))).comp c.operator.val ∈
    (N).mixedCompactOperators (T) at h
  rw [d.grading_square] at h
  simpa only [neg_sub] using ((N).mixedCompactOperators (T)).neg_mem h

end ChangeInputs

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C]
    (μ : Measure G) [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]

include μ in
theorem exists_generalGradedProduct (hc : star c.operator=c.operator) (hd : star d.operator=d.operator) :
    ∃ e : GradedKasparovCycle.{w,_,_,_} (CoefficientGrading.trivial α) κC, star e.operator=e.operator ∧
      Continuous (fun g : G => e.E.translate g e.operator) ∧ ∃ X, GradedCycleProductWith κB d c e X := by
  let : SeparableSpace (M').V := (M').separableSpace_of_countablyGenerated d.countablyGenerated
  let : SeparableSpace (N).V := (N).separableSpace_of_countablyGenerated c.countablyGenerated
  let : SeparableSpace (T).V := (T).separableSpace_of_countablyGenerated
    (c.correspondence.tensor_countablyGenerated (M') d.countablyGenerated)
  obtain ⟨p,hp⟩ := Bost.LocallyCompact.exists_haarAveragingWeight μ
  obtain ⟨hcA,hcC,hcS⟩ := c.exists_gradedRegularization μ p hp
  obtain ⟨hdA,hdC,hdS⟩ := d.exists_gradedRegularization μ p hp
  let c' := c.gradedWithOperator (c.gradedRegularOperator μ p) hcA hcC
  let d' := d.gradedWithOperator (d.gradedRegularOperator μ p) hdA hdC
  let : SeparableSpace d'.E.hilbert.V := inferInstanceAs (SeparableSpace (M').V)
  let : SeparableSpace (c'.correspondence.tensorHilbert d'.E.hilbert).V := inferInstanceAs (SeparableSpace (T).V)
  let : PartialOrder (c'.correspondence.tensorEquivariant d'.E).hilbert.adjointable := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (c'.correspondence.tensorEquivariant d'.E).hilbert.adjointable := CStarAlgebra.spectralOrderedRing _
  have hco : Continuous fun g : G => c'.E.translate g c'.operator := c.gradedRegularOperator_orbit μ p
  have hdo : Continuous fun g : G => d'.E.translate g d'.operator := d.gradedRegularOperator_orbit μ p
  obtain ⟨Q,hQ,hOdd,hConn,hQC⟩ := exists_continuousGradedConnection d' c' μ hcS hco
  obtain ⟨w,hmC,hnC⟩ := exists_gradedProductPartition d' c' μ Q hdS hcS hdo hQ hQC hOdd hConn
  have hAmp : Continuous fun g : G => (c'.correspondence.tensorEquivariant d'.E).translate g
      (c'.correspondence.tensorAmpHom d'.E.hilbert d'.operator) := productAmp_orbit d' c' d'.operator hdo
  have hCont := w.continuous_operator_orbit (c'.correspondence.tensorEquivariant d'.E).conjugationStarAlgHom hmC hnC hAmp hQC
  let e := productCycleOfPartition d' c' Q w hdS hQ hOdd hCont
  exact ⟨e,w.operator_selfAdjoint.star_eq,hCont,col,
    c.productCycleOfPartition_originalWitness d d'.operator c'.operator hdA hcA hdC hcC hc
      (d.gradedRegularOperator_local_right μ hd p hp) (c.gradedRegularOperator_local_left μ hc p hp)
      Q w hdS hQ hOdd hCont hConn⟩

end Bost.Analytic.GradedKasparovCycle
