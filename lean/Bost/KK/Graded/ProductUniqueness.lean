module

public import Bost.KK.Graded.ProductBridge
public import Bost.KK.Graded.ProductTransport
public import Bost.KK.Graded.TensorPerturbation

@[expose] public noncomputable section

namespace Bost.Analytic.GradedKasparovCycle

open Bost.KK.Graded Bost.Statement ContinuousLinearMap MeasureTheory MeasureTheory.Measure TopologicalSpace

universe w

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
    [β.PreservesStar] [γ.PreservesStar]
    (d : GradedKasparovCycle.{w,_,_,_} (CoefficientGrading.trivial α) κB) (c : GradedKasparovCycle.{w,_,_,_} κB κC)

local notation "Md" => d.E.hilbert
local notation "H" => c.correspondence.tensorHilbert d.E.hilbert
local notation "E" => c.correspondence.tensorEquivariant d.E
local notation "L" => HilbertModule.adjointable (H)
local notation "J" => HilbertModule.compactClosedStarIdeal (H)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "Γ" => GradedModuleData.gradeConjHom (d.tensorModuleGrading c)
local notation "amp" => c.correspondence.tensorAmpHom (Md)
local notation "P" => amp d.operator
local notation "π" => fun a : A => amp (d.correspondence.repAdj a)
local notation "rep" => c.correspondence.tensorRepresentation d.correspondence
local notation "col" => c.correspondence.generalTensorCreation (Md)

local instance uniquenessOrder : PartialOrder L := CStarAlgebra.spectralOrder _
local instance uniquenessStarOrder : StarOrderedRing L := CStarAlgebra.spectralOrderedRing _

theorem uniquenessSelfAdjoint {R : Type*} [NonUnitalSemiring R] [StarRing R] (p f x y : R)
    (hp : IsSelfAdjoint p) (hf : IsSelfAdjoint f) (hxy : star x=y) : IsSelfAdjoint (x*(p*f+f*p)*y) := by
  subst y
  refine IsSelfAdjoint.conjugate ?_ x
  rw [IsSelfAdjoint,star_add,star_mul,star_mul,hp.star_eq,hf.star_eq,add_comm]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] [β.PreservesStar] [γ.PreservesStar] in
theorem gradedUniqueness_positive (hc : star c.operator=c.operator) (F : L) (hF : star F=F)
    (hConn : c.GeneralTensorConnection d F)
    (hCom : ∀ a, (F.val*(rep) a-(rep) a*F.val) ∈ (H).compactOperators)
    (S : HilbertModule.adjointable (Md)) (hS : star S=S)
    (hOdd : d.moduleGrading.gradeConj (d.operator-S)= -(d.operator-S))
    (hK : ∀ a, ((d.operator-S)*d.correspondence.repAdj a).val ∈ (Md).compactOperators)
    (a : A) (hPos : ∃ k ∈ (H).compactOperators, KasparovCycle.IsPositiveOperator (M := (H))
      ((rep) a*(((amp) d.operator).val*F.val+F.val*((amp) d.operator).val)*(rep) (star a)+k)) :
    0≤(q) ((π) a*((amp S)*F+F*(amp S))*(π) (star a)) := by
  have hPs : IsSelfAdjoint (amp S) := (show IsSelfAdjoint S from hS).map (amp)
  have hFs : IsSelfAdjoint F := hF
  have hStar : star ((π) a)=(π) (star a) :=
    (map_star (amp) (d.correspondence.repAdj a)).symm.trans (congrArg (amp) (d.correspondence.repAdj_star a))
  have h := uniquenessSelfAdjoint (amp S) F ((π) a) ((π) (star a)) hPs hFs hStar
  refine gradedProductPositiveToQuotient d c _ h ?_
  exact c.gradedTensorLocalizedAnticommutator_perturb d hc F hF hConn hCom d.operator S hOdd hK a hPos

def uniquenessAdmissibleData (F : L) : Prop :=
  (∀ x : (H).V, (d.tensorModuleGrading c).grading (F.val x) = -F.val ((d.tensorModuleGrading c).grading x)) ∧
  (∀ a : A, F.val*(rep) a-(rep) ((CoefficientGrading.trivial α).grade a)*F.val ∈ (H).compactOperators) ∧
  (∀ a, (F.val*F.val-1)*(rep) a ∈ (H).compactOperators) ∧
  (∀ a, (F.val-(star F).val)*(rep) a ∈ (H).compactOperators) ∧
  (∀ (g : G) (a : A), ((E).translateMap g F.val-F.val)*(rep) a ∈ (H).compactOperators)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] in
theorem uniquenessAdmissibleIff (hd : star d.operator=d.operator) (V : L) (v : gradedProductPartition d c V)
    (hV : star V=V) (hVOdd : (Γ) V= -V) (hvC : Continuous fun g : G => (E).translate g v.operator) (F : L) :
    (productCycleOfPartition d c V v hd hV hVOdd hvC).GradedAdmissibleOperator F ↔
      uniquenessAdmissibleData d c F :=
  Iff.rfl

def uniquenessContinuityData (F : L) : Prop :=
  ∀ a : A, Continuous fun g : G => ((E).translateMap g F.val-F.val)*(rep) a

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] in
theorem uniquenessWithEq (hd : star d.operator=d.operator)
    (V : L) (v : gradedProductPartition d c V) (hV : star V=V) (hVOdd : (Γ) V= -V)
    (hvC : Continuous fun g : G => (E).translate g v.operator)
    (W : L) (w : gradedProductPartition d c W) (hW : star W=W) (hWOdd : (Γ) W= -W)
    (hwC : Continuous fun g : G => (E).translate g w.operator) (F : L) (h₁ h₂ hC₁ hC₂) :
    (productCycleOfPartition d c W w hd hW hWOdd hwC).gradedWithOperator F h₁ hC₁ =
      (productCycleOfPartition d c V v hd hV hVOdd hvC).gradedWithOperator F h₂ hC₂ := by
  unfold productCycleOfPartition gradedWithOperator
  rfl

theorem uniquenessAnti {R T : Type*} [CStarAlgebra R] [CStarAlgebra T] [PartialOrder T]
    (f : R →⋆ₐ[ℂ] T) (u v w X : R) (hu : f u=star (f v)) (hw : w=v) (h : 0 ≤ f (u * X * w)) :
    0 ≤ star (f v) * f X * f v := by
  subst w
  rwa [map_mul,map_mul,hu] at h

omit [T2Space G] in
theorem uniquenessBridge [SeparableSpace A] (μ : Measure G) [IsHaarMeasure μ] [SeparableSpace (Md).V] [SeparableSpace (H).V]
    (hd : star d.operator=d.operator) (hc : star c.operator=c.operator)
    (hdo : Continuous fun g : G => d.E.translate g d.operator)
    {I : Type*} [Finite I] (i₀ : I) (Q : I → L) (hQ : ∀ i, star (Q i)=Q i)
    (hQC : ∀ i, Continuous fun g : G => (E).translate g (Q i))
    (hConn : ∀ i, c.GeneralTensorConnection d (Q i)) (hOdd : ∀ i, (Γ) (Q i)= -(Q i))
    (hPos : ∀ i a, 0≤(q) ((π) a*((P)*Q i+Q i*(P))*(π) (star a)))
    (hData : ∀ i, uniquenessAdmissibleData d c (Q i))
    (V : L) (v : gradedProductPartition d c V) (hV : star V=V) (hVOdd : (Γ) V= -V)
    (hvC : Continuous fun g : G => (E).translate g v.operator) :
    ∃ W : gradedProductPartition d c (Q i₀), ∃ hWC : Continuous fun g : G => (E).translate g W.operator,
      ∀ (i : I) (hF : (productCycleOfPartition d c V v hd hV hVOdd hvC).GradedAdmissibleOperator (Q i)),
        ∃ hC, GradedClassRel (productCycleOfPartition d c (Q i₀) W hd (hQ i₀) (hOdd i₀) hWC)
          ((productCycleOfPartition d c V v hd hV hVOdd hvC).gradedWithOperator (Q i) hF hC) := by
  obtain ⟨W,hWC,hBridge⟩ := exists_gradedProductBridge d c Q i₀ μ hd hc hdo hQ hQC hConn hOdd hPos
  refine ⟨W,hWC,fun i hF => ?_⟩
  have hStar (a : A) : (q) ((π) (star a))=star ((q) ((π) a)) :=
    (congrArg (fun x => (q) x) ((congrArg (amp) (d.correspondence.repAdj_star a)).symm.trans
      (map_star (amp) (d.correspondence.repAdj a)))).trans (map_star (q) ((π) a))
  have hAnti (a : A) :
      0 ≤ star ((q) ((π) a))*(q) (W.operator*Q i+Q i*W.operator)*(q) ((π) a) :=
    uniquenessAnti (q) ((π) (star a)) ((π) a) ((π) (star (star a))) (W.operator*Q i+Q i*W.operator)
      (hStar a) (congrArg (π) (star_star a)) (hBridge i (star a))
  have hFe : (productCycleOfPartition d c (Q i₀) W hd (hQ i₀) (hOdd i₀) hWC).GradedAdmissibleOperator (Q i) :=
    (uniquenessAdmissibleIff d c hd (Q i₀) W (hQ i₀) (hOdd i₀) hWC (Q i)).2 (hData i)
  obtain ⟨hFC,h⟩ := graded_positiveOperatorHomotopy
    (productCycleOfPartition d c (Q i₀) W hd (hQ i₀) (hOdd i₀) hWC) (Q i) hFe W.operator_selfAdjoint
    (hQ i) hWC (hQC i) hAnti
  have hCont : uniquenessContinuityData d c (Q i) := hFC
  have heq := uniquenessWithEq d c hd V v hV hVOdd hvC (Q i₀) W (hQ i₀) (hOdd i₀) hWC (Q i)
    hFe hF hFC hCont
  refine ⟨hCont,?_⟩
  rw [← heq]
  exact Relation.EqvGen.rel _ _ h

variable (hd : star d.operator=d.operator)
    [SeparableSpace A] [SeparableSpace B] [SeparableSpace C]
    (μ : Measure G) [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]

include hd μ in
theorem gradedProducts_have_commonClass_general {I : Type*} [Finite I] (i₀ : I)
    (hc : star c.operator=c.operator)
    (z : I → GradedKasparovCycle.{w,_,_,_} (CoefficientGrading.trivial α) κC)
    (T : ∀ i, (Md).V →L[ℂ] (c.E.hilbert.V →L[ℂ] (z i).E.hilbert.V))
    (hZ : ∀ i, GradedCycleProductWith κB d c (z i) (T i))
    (hZS : ∀ i, star (z i).operator=(z i).operator)
    (hZC : ∀ i, Continuous fun g : G => (z i).E.translate g (z i).operator) :
    ∃ e : GradedKasparovCycle.{w,_,_,_} (CoefficientGrading.trivial α) κC,
      ∀ i, GradedClassRel e (z i) := by
  let : SeparableSpace (Md).V := (Md).separableSpace_of_countablyGenerated d.countablyGenerated
  let : SeparableSpace (H).V := (H).separableSpace_of_countablyGenerated
    (c.correspondence.tensor_countablyGenerated (Md) d.countablyGenerated)
  let : SeparableSpace (c.E.hilbert.V) := c.E.hilbert.separableSpace_of_countablyGenerated c.countablyGenerated
  obtain ⟨p,hp⟩ := Bost.LocallyCompact.exists_haarAveragingWeight μ
  obtain ⟨hcA,hcC,hcS⟩ := c.exists_gradedRegularization μ p hp
  obtain ⟨hdA,hdC,hdS⟩ := d.exists_gradedRegularization μ p hp
  let S : (Md).adjointable := d.gradedRegularOperator μ p
  let R : c.E.hilbert.adjointable := c.gradedRegularOperator μ p
  let cc := c.gradedWithOperator R hcA hcC
  let dd := d.gradedWithOperator S hdA hdC
  let : SeparableSpace dd.E.hilbert.V := inferInstanceAs (SeparableSpace (Md).V)
  let : SeparableSpace (cc.correspondence.tensorHilbert dd.E.hilbert).V :=
    inferInstanceAs (SeparableSpace (H).V)
  have hco : Continuous fun g : G => cc.E.translate g cc.operator := c.gradedRegularOperator_orbit μ p
  have hdo : Continuous fun g : G => dd.E.translate g dd.operator := d.gradedRegularOperator_orbit μ p
  have hLocal₁ : ∀ a, ((S-d.operator)*d.correspondence.repAdj a).val ∈ (Md).compactOperators :=
    d.gradedRegularOperator_local_right μ hd p hp
  have hLocal₂ : ∀ a, (c.correspondence.repAdj a*(R-c.operator)).val ∈ c.E.hilbert.compactOperators :=
    c.gradedRegularOperator_local_left μ hc p hp
  obtain ⟨V,hV,hVOdd,hVConn,hVC⟩ := exists_continuousGradedConnection dd cc μ hcS hco
  obtain ⟨v,hvm,hvn⟩ := exists_gradedProductPartition dd cc μ V hdS hcS hdo hV hVC hVOdd hVConn
  have hPC := productAmp_orbit dd cc dd.operator hdo
  have hvC := v.continuous_operator_orbit
    (cc.correspondence.tensorEquivariant dd.E).conjugationStarAlgHom hvm hvn hPC hVC
  let b := productCycleOfPartition dd cc V v hdS hV hVOdd hvC
  have hB : GradedCycleProductWith κB d c b (col) :=
    c.productCycleOfPartition_originalWitness d S R hdA hcA hdC hcC hc
      hLocal₁ hLocal₂ V v hdS hV hVOdd hvC hVConn
  let Q (i : I) : (H).adjointable := gradedTransportOperator hB (hZ i)
  have hQ (i : I) : star (Q i)=Q i := gradedTransport_star hB (hZ i) (hZS i)
  have hQC (i : I) : Continuous fun g : G => (E).translate g (Q i) :=
    gradedTransportOrbit hB (hZ i) (hZC i)
  have hAdm (i : I) : b.GradedAdmissibleOperator (Q i) := gradedTransport_admissible hB (hZ i)
  have hOriginal (i : I) := gradedTransport_productWith hB (hZ i) (gradedTransportDefect hB (hZ i))
  have hConnOriginal (i : I) : c.GeneralTensorConnection d (Q i) := by
    intro x
    have h₀ : (col (d.grading x)).comp c.operator.val-(Q i).val.comp (col (d.grading (d.grading x))) ∈
        c.E.hilbert.mixedCompactOperators (H) := (hOriginal i).2.2.2.2.2.1 (d.grading x)
    rw [d.grading_square] at h₀
    have h' := (c.E.hilbert.mixedCompactOperators (H)).neg_mem h₀
    rw [neg_sub] at h'
    exact h'
  have hConn (i : I) : cc.GeneralTensorConnection dd (Q i) := by
    intro x
    have hk := c.generalTensorCreation_comp_localCompact (Md) d.countablyGenerated
      (R-c.operator).val hLocal₂ (d.grading x)
    have h := (c.E.hilbert.mixedCompactOperators (H)).sub_mem (hConnOriginal i x) hk
    have he : (Q i).val.comp (col x)-(col (d.grading x)).comp c.operator.val-
        (col (d.grading x)).comp (R-c.operator).val = (Q i).val.comp (col x)-(col (d.grading x)).comp R.val := by
      rw [show (R-c.operator).val=R.val-c.operator.val from rfl,comp_sub]
      abel
    exact he ▸ h
  have hQOdd (i : I) : (Γ) (Q i)= -(Q i) := by
    have h : ∀ y : (H).V, (d.tensorModuleGrading c).grading ((Q i).val y) =
        -(Q i).val ((d.tensorModuleGrading c).grading y) := (hAdm i).1
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change (d.tensorModuleGrading c).grading ((Q i).val ((d.tensorModuleGrading c).grading x)) = -(Q i).val x
    rw [h,(d.tensorModuleGrading c).grading_square]
  have hPos (i : I) (a : A) :
      0≤(q) ((π) a*((amp S)*Q i+Q i*(amp S))*(π) (star a)) := by
    have h₇ : ∃ K : (H).adjointable, (∀ x y, K.val (col x y)=col (d.operator.val x) y) ∧
        ∀ a, ∃ k ∈ (H).compactOperators, KasparovCycle.IsPositiveOperator (M := (H))
          ((rep) a*(K.val*(Q i).val+(Q i).val*K.val)*(rep) (star a)+k) := (hOriginal i).2.2.2.2.2.2
    obtain ⟨K,hK,hPositive⟩ := h₇
    have hKP : K=(P) := by
      apply Subtype.ext
      apply c.correspondence.tensor_ext (Md)
      intro x y
      exact (hK x y).trans (c.correspondence.tensorAmpHom_creation (Md) d.operator x y).symm
    have hp₀ := hPositive a
    rw [hKP] at hp₀
    have hSOdd : d.moduleGrading.gradeConjHom S= -S := dd.gradeConj_operator
    have hDOdd : d.moduleGrading.gradeConjHom d.operator= -d.operator := d.gradeConj_operator
    have hDiff : d.moduleGrading.gradeConj (d.operator-S)= -(d.operator-S) := by
      change d.moduleGrading.gradeConjHom (d.operator-S)=_
      rw [map_sub,hSOdd,hDOdd,neg_sub_neg,neg_sub]
    have hKS (a : A) : ((d.operator-S)*d.correspondence.repAdj a).val∈(Md).compactOperators := by
      rw [← neg_sub,neg_mul]
      exact (Md).compactOperators.neg_mem (hLocal₁ a)
    exact gradedUniqueness_positive d c hc (Q i) (hQ i) (hConnOriginal i)
      (gradedTransport_admissible hB (hZ i)).2.1 S hdS hDiff hKS a hp₀
  have hData (i : I) : uniquenessAdmissibleData dd cc (Q i) :=
    (uniquenessAdmissibleIff dd cc hdS V v hV hVOdd hvC (Q i)).1 (hAdm i)
  obtain ⟨W,hWC,hCommon⟩ := uniquenessBridge dd cc μ hdS hcS hdo i₀ Q hQ hQC hConn hQOdd hPos
    hData V v hV hVOdd hvC
  refine ⟨productCycleOfPartition dd cc (Q i₀) W hdS (hQ i₀) (hQOdd i₀) hWC,fun i => ?_⟩
  obtain ⟨hFC,h₁⟩ := hCommon i (hAdm i)
  have h₂ := gradedTransportHomotopic hB (hZ i) hFC
  exact Relation.EqvGen.trans _ _ _ h₁ (Relation.EqvGen.rel _ _ h₂)

end Bost.Analytic.GradedKasparovCycle
