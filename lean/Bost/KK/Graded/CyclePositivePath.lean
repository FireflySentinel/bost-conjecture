module

public import Bost.KK.Graded.RelativeCalkin
public import Bost.KK.Graded.PositivePath
public import Bost.KK.Graded.OperatorHomotopy
public import Bost.KK.Graded.GradingAction
public import Bost.KK.Graded.ConnectionNormalizer

@[expose] public noncomputable section

open scoped unitInterval

namespace Bost.Analytic.GradedKasparovCycle

open Bost.KK.Graded Bost.Statement

section Quotient

variable {D₁ : Type*} [CStarAlgebra D₁] (I₁ : OAI.Pureness.ClosedStarIdeal D₁)

local instance cyclePathGenericOrder : PartialOrder D₁ := CStarAlgebra.spectralOrder _
local instance cyclePathGenericStarOrder : StarOrderedRing D₁ := CStarAlgebra.spectralOrderedRing _

@[reducible] def cyclePathCast {R : Type*} [CStarAlgebra R] (f : D₁ →⋆ₐ[ℂ] R) : D₁ →⋆ₐ[ℂ] R := f

@[reducible] def cyclePathMap := cyclePathCast (R := I₁.Quotient) I₁.quotientStarHom

private theorem cyclePathMap_eq_zero {x : D₁} : cyclePathMap I₁ x=0 ↔ x∈I₁.ideal :=
  I₁.quotientStarHom_eq_zero

def cyclePathFun (x : D₁) : I₁.Quotient := cyclePathMap I₁ x

theorem cyclePathFun_sub (x y : D₁) : cyclePathFun I₁ (x-y)=cyclePathFun I₁ x-cyclePathFun I₁ y :=
  map_sub (cyclePathMap I₁) x y

theorem cyclePathFun_mul (x y : D₁) : cyclePathFun I₁ (x*y)=cyclePathFun I₁ x*cyclePathFun I₁ y :=
  map_mul (cyclePathMap I₁) x y

theorem cyclePathFun_one : cyclePathFun I₁ 1=1 := map_one (cyclePathMap I₁)

theorem cyclePathFun_eq_zero {x : D₁} : cyclePathFun I₁ x=0 ↔ x∈I₁.ideal := I₁.quotientStarHom_eq_zero

end Quotient

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [Fact (IsCStar ℂ B)]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {κB : CoefficientGrading β}
    (c : GradedKasparovCycle (CoefficientGrading.trivial α) κB)

local notation "E" => c.E
local notation "M" => EquivariantHilbertModule.hilbert (E)
local notation "D" => HilbertModule.adjointable (M)
local notation "J" => HilbertModule.compactClosedStarIdeal (M)
local notation "q" => cyclePathMap (J)
local notation "Γ" => c.moduleGrading.gradeConjHom
local notation "Γq" => c.moduleGrading.calkinGrade
local notation "S" => EquivariantHilbertModule.normContinuousEndomorphisms (E)

local instance cyclePathOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance cyclePathStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _
local instance : Fact (IsClosed (S : Set D)) := ⟨(E).isClosed_normContinuousEndomorphisms⟩

def cyclePathRep (a : A) : (J).Quotient := (q) (c.correspondence.repAdj a)
local notation "ρ" => cyclePathRep c
def cyclePathComm : StarSubalgebra ℂ D := relativeCommutant (q) (ρ) (S)
local notation "N" => cyclePathComm c

omit [IsTopologicalGroup G] [Fact (IsCStar ℂ B)] in
theorem cyclePath_repStar (a : A) : (ρ) (star a)=star ((ρ) a) := by
  change (q) (c.correspondence.repAdj (star a))=star ((q) (c.correspondence.repAdj a))
  rw [← c.correspondence.repAdj_star,map_star]

local notation "hρ" => cyclePath_repStar c

local instance (priority := high) cyclePathCommCStar : CStarAlgebra N :=
  StarSubalgebra.cstarAlgebra N (h_closed:=isClosed_relativeCommutant (q) (ρ) (S) Fact.out)
local instance cyclePathLocalOrder : type_of% (CStarAlgebra.spectralOrder N) := CStarAlgebra.spectralOrder N
local instance cyclePathLocalStarOrder : type_of% (CStarAlgebra.spectralOrderedRing N) := CStarAlgebra.spectralOrderedRing N

def cyclePathIdeal : OAI.Pureness.ClosedStarIdeal N := relativeCompactIdeal (q) (ρ) (S) (hρ)
local notation "J₀" => cyclePathIdeal c
local notation "q₀" => cyclePathFun (J₀)
local instance cyclePathQuotientZero : Zero (J₀).Quotient := inferInstance
local instance cyclePathQuotientOne : One (J₀).Quotient := inferInstance

omit [IsTopologicalGroup G] [Fact (IsCStar ℂ B)] in
private theorem cyclePath_gradePreserves (a : A) : (Γq) ((ρ) a)=(ρ) a := by
  change (q) ((Γ) (c.correspondence.repAdj a))=_
  rw [show (Γ) (c.correspondence.repAdj a)=c.correspondence.repAdj a from c.gradeConj_repAdj a]
  rfl

omit [IsTopologicalGroup G] [Fact (IsCStar ℂ B)] in
private theorem cyclePath_gradePreservesContinuous (x : D) (hx : x∈S) : (Γ) x∈S := by
  change Continuous (fun g : G => (E).translate g ((Γ) x))
  have h : Continuous fun g : G => (E).translate g x := hx
  exact (c.moduleGrading.gradeConjHom_continuous.comp h).congr fun g => (c.moduleGrading.gradeConj_translate g x).symm

private abbrev cyclePath_gradeLocal : N →⋆ₐ[ℂ] N :=
  relativeCommutantMap (q) (ρ) (S) (hρ) (η:=(Γ)) (ηR:=(Γq))
    (fun _ => rfl) (fun a => ⟨a,c.cyclePath_gradePreserves a⟩) c.cyclePath_gradePreservesContinuous

private abbrev cyclePath_gradeLocalQuotient : (J₀).Quotient →⋆ₐ[ℂ] (J₀).Quotient :=
  relativeCalkinMap (q) (ρ) (S) (hρ) (η:=(Γ)) (ηR:=(Γq))
    (fun _ => rfl) (fun a => ⟨a,c.cyclePath_gradePreserves a⟩) c.cyclePath_gradePreservesContinuous

omit [IsTopologicalGroup G] [Fact (IsCStar ℂ B)] in
private theorem cyclePath_translateRep (g : G) (a : A) :
    familyCalkinTranslate (E) g ((ρ) a)=(ρ) (α g a) :=
  congrArg (q) (Subtype.ext (c.representation_equivariant g a))

omit [Fact (IsCStar ℂ B)] in
private theorem cyclePath_translatePreservesContinuous (g : G) (x : D) (hx : x∈S) :
    (E).conjugationStarAlgHom g x∈S :=
  ((E).normContinuousTranslate g ((E).mkNormContinuousEndomorphism x hx)).property

omit [IsTopologicalGroup G] [Fact (IsCStar ℂ B)] in
private theorem cyclePath_translateRep_surj (g : G) (a : A) :
    ∃ b, familyCalkinTranslate (E) g ((ρ) b)=(ρ) a := by
  refine ⟨α g⁻¹ a,(c.cyclePath_translateRep g (α g⁻¹ a)).trans ?_⟩
  rw [← α.mul_apply,mul_inv_cancel,α.one_apply]

private abbrev cyclePath_translateLocal (g : G) : N →⋆ₐ[ℂ] N :=
  relativeCommutantMap (q) (ρ) (S) (hρ) (η:=(E).conjugationStarAlgHom g) (ηR:=familyCalkinTranslate (E) g)
    (fun _ => rfl) (c.cyclePath_translateRep_surj g) (c.cyclePath_translatePreservesContinuous g)

private abbrev cyclePath_translateLocalQuotient (g : G) : (J₀).Quotient →⋆ₐ[ℂ] (J₀).Quotient :=
  relativeCalkinMap (q) (ρ) (S) (hρ) (η:=(E).conjugationStarAlgHom g) (ηR:=familyCalkinTranslate (E) g)
    (fun _ => rfl) (c.cyclePath_translateRep_surj g) (c.cyclePath_translatePreservesContinuous g)

omit [IsTopologicalGroup G] [Fact (IsCStar ℂ B)] in
private theorem cyclePath_operatorMem (T : D) (hT : c.GradedAdmissibleOperator T)
    (hC : Continuous fun g : G => (E).translate g T) : T∈N := by
  refine (mem_relativeCommutant (q) (ρ) (S) (hρ) T).mpr ⟨fun a => ?_,hC⟩
  let R := c.correspondence.repAdj a
  have h : T*R-R*T∈(J).ideal := ((M).mem_compactIdeal _).mpr (hT.2.1 a)
  have hz := (cyclePathMap_eq_zero (J)).mpr h
  exact (sub_eq_zero.mp (by simpa only [map_sub,map_mul,cyclePathRep] using hz)).symm

omit [IsTopologicalGroup G] [Fact (IsCStar ℂ B)] in
private theorem cyclePath_operatorSquare {T : N} (hT : c.GradedAdmissibleOperator T.val) :
    (q₀) T*(q₀) T=1 := by
  suffices (q₀) (T*T-1)=0 from (cyclePathFun_mul (J₀) T T).symm.trans
    ((sub_eq_zero.mp ((cyclePathFun_sub (J₀) (T*T) 1).symm.trans this)).trans (cyclePathFun_one (J₀)))
  apply (cyclePathFun_eq_zero (J₀)).mpr
  apply (mem_relativeCompactIdeal (q) (ρ) (S) (hρ) _).mpr
  intro a
  have h := ((M).mem_compactIdeal ((T.val*T.val-1)*c.correspondence.repAdj a)).mpr (hT.2.2.1 a)
  exact (map_mul (q) _ _).symm.trans ((cyclePathMap_eq_zero (J)).mpr h)

omit [Fact (IsCStar ℂ B)] in
private theorem cyclePath_operatorFixed {T : N} (hT : c.GradedAdmissibleOperator T.val) (g : G) :
    c.cyclePath_translateLocalQuotient g ((q₀) T)=(q₀) T := by
  suffices (q₀) (c.cyclePath_translateLocal g T-T)=0 from
    sub_eq_zero.mp ((cyclePathFun_sub (J₀) (c.cyclePath_translateLocal g T) T).symm.trans this)
  apply (cyclePathFun_eq_zero (J₀)).mpr
  apply (mem_relativeCompactIdeal (q) (ρ) (S) (hρ) _).mpr
  intro a
  have h := ((M).mem_compactIdeal (((E).translate g T.val-T.val)*c.correspondence.repAdj a)).mpr
    (hT.2.2.2.2 g a)
  exact (map_mul (q) _ _).symm.trans ((cyclePathMap_eq_zero (J)).mpr h)

omit [IsTopologicalGroup G] [Fact (IsCStar ℂ B)] in
private theorem cyclePath_operatorOdd {T : N} (hT : c.GradedAdmissibleOperator T.val) :
    c.cyclePath_gradeLocal T= -T := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change c.grading (T.val.val (c.grading x))= -T.val.val x
  rw [hT.1,c.grading_square]

omit [Fact (IsCStar ℂ B)] in
private theorem cyclePath_admissible {T : N} (hT : IsSelfAdjoint T) (hOdd : c.cyclePath_gradeLocal T= -T)
    (hSq : (q₀) T*(q₀) T=1) (hEq : ∀ g, c.cyclePath_translateLocalQuotient g ((q₀) T)=(q₀) T) :
    c.GradedAdmissibleOperator T.val := by
  have hOdd' : (Γ) T.val=-T.val := congrArg Subtype.val hOdd
  have hOdd'' (x : (M).V) := c.moduleGrading.grade_action_of_eigen T.val (-1)
    (by rw [neg_smul,one_smul]; exact hOdd') x
  refine ⟨fun x => by rw [← neg_one_smul ℂ]; exact hOdd'' x,?_,?_,?_,?_⟩
  · intro a
    let R := c.correspondence.repAdj a
    have hz : (q) (T.val*R-R*T.val)=0 := by
      rw [map_sub,map_mul,map_mul,sub_eq_zero]
      exact (relativeCommute (q) (ρ) (S) (hρ) T a).symm
    exact ((M).mem_compactIdeal _).mp ((cyclePathMap_eq_zero (J)).mp hz)
  · have hz : (q₀) (T*T-1)=0 := (cyclePathFun_sub (J₀) (T*T) 1).trans
      (sub_eq_zero.mpr ((cyclePathFun_mul (J₀) T T).trans (hSq.trans (cyclePathFun_one (J₀)).symm)))
    have h := (mem_relativeCompactIdeal (q) (ρ) (S) (hρ) _).mp ((cyclePathFun_eq_zero (J₀)).mp hz)
    intro a
    exact ((M).mem_compactIdeal _).mp ((cyclePathMap_eq_zero (J)).mp ((map_mul (q) _ _).trans (h a)))
  · have h : star T.val=T.val := congrArg Subtype.val hT.star_eq
    intro a
    rw [h,sub_self,zero_mul]
    exact (M).compactOperators.zero_mem
  · intro g a
    have hz : (q₀) (c.cyclePath_translateLocal g T-T)=0 :=
      (cyclePathFun_sub (J₀) (c.cyclePath_translateLocal g T) T).trans (sub_eq_zero.mpr (hEq g))
    have h := (mem_relativeCompactIdeal (q) (ρ) (S) (hρ) _).mp ((cyclePathFun_eq_zero (J₀)).mp hz)
    exact ((M).mem_compactIdeal _).mp ((cyclePathMap_eq_zero (J)).mp ((map_mul (q) _ _).trans (h a)))

omit [Fact (IsCStar ℂ B)] in
private theorem cyclePath_jointDefect (P : C(I,N)) (a : A) :
    Continuous fun z : G × I =>
      ((E).translateMap z.1 (P z.2).val.val-(P z.2).val.val)*c.representation a := by
  let F : N → (E).NormContinuousEndomorphismAlgebra :=
    fun T => (E).mkNormContinuousEndomorphism T.val T.property.2
  have hF : Continuous F := continuous_subtype_val.subtype_mk _
  have h := (E).normContinuousEndomorphismAction.continuous_uncurry.comp
    (continuous_fst.prodMk ((hF.comp P.continuous).comp continuous_snd))
  have hNorm : Continuous (E).normContinuousEndomorphismsInclusion := continuous_subtype_val
  have hT := continuous_subtype_val.comp (hNorm.comp h)
  have hS := continuous_subtype_val.comp (continuous_subtype_val.comp (P.continuous.comp (continuous_snd : Continuous (Prod.snd : G × I → I))))
  exact (hT.sub hS).mul continuous_const

theorem graded_positiveOperatorHomotopy (F : D) (hF : c.GradedAdmissibleOperator F)
    (hcS : IsSelfAdjoint c.operator) (hFS : IsSelfAdjoint F)
    (hcC : Continuous fun g : G => (E).translate g c.operator)
    (hFC : Continuous fun g : G => (E).translate g F)
    (hPos : ∀ a, 0≤ star ((ρ) a)*(q) (c.operator*F+F*c.operator)*(ρ) a) :
    ∃ hC : ∀ a, Continuous fun g : G => ((E).translateMap g F.val-F.val)*c.representation a,
      GradedHomotopic c (c.gradedWithOperator F hF hC) := by
  let x : N := ⟨c.operator,c.cyclePath_operatorMem c.operator c.gradedOperator_admissible hcC⟩
  let y : N := ⟨F,c.cyclePath_operatorMem F hF hFC⟩
  have hxs : IsSelfAdjoint x := Subtype.ext hcS.star_eq
  have hys : IsSelfAdjoint y := Subtype.ext hFS.star_eq
  have ha : IsSelfAdjoint (x*y+y*x) := Subtype.ext (show star (c.operator*F+F*c.operator)=c.operator*F+F*c.operator by
    rw [star_add,star_mul,star_mul,hcS.star_eq,hFS.star_eq,add_comm])
  have hPos' : 0≤(q₀) (x*y+y*x) := relativeCalkin_nonneg (q) (ρ) (S) (hρ) _ ha hPos
  obtain ⟨P,hP₀,hP₁,hP⟩ := exists_gradedPositivePath (J₀) c.cyclePath_gradeLocal c.cyclePath_gradeLocalQuotient
    c.cyclePath_translateLocalQuotient
    (fun T => Subtype.ext (c.moduleGrading.gradeConj_square T.val)) (fun _ => rfl) x y hxs hys
    (c.cyclePath_operatorOdd c.gradedOperator_admissible) (c.cyclePath_operatorOdd hF)
    (c.cyclePath_operatorSquare c.gradedOperator_admissible) (c.cyclePath_operatorSquare hF)
    (c.cyclePath_operatorFixed c.gradedOperator_admissible) (c.cyclePath_operatorFixed hF) hPos'
  let L : C(I,D) := ⟨fun t => (P t).val,continuous_subtype_val.comp P.continuous⟩
  have hL (t : I) : c.GradedAdmissibleOperator (L t) :=
    c.cyclePath_admissible (hP t).1 (hP t).2.1 (hP t).2.2.1 (hP t).2.2.2
  let hJoint := c.cyclePath_jointDefect P
  have h₀ : L 0=c.operator := congrArg Subtype.val hP₀
  have h₁ : L 1=F := congrArg Subtype.val hP₁
  have hC (a : A) : Continuous fun g : G => ((E).translateMap g F.val-F.val)*c.representation a := by
    have h := (hJoint a).comp (Continuous.prodMk_left (1:I) : Continuous fun g : G => (g,(1:I)))
    rw [← h₁]
    exact h
  refine ⟨hC,⟨⟨c.gradedOperatorPathCycle L hL hJoint,?_,?_⟩⟩⟩
  · have he := c.gradedOperatorPathEvaluation L hL hJoint 0
    rw [c.gradedWithOperator_eq _ _ _ h₀] at he
    exact he
  · have he := c.gradedOperatorPathEvaluation L hL hJoint 1
    cases h₁
    exact he

end Bost.Analytic.GradedKasparovCycle
