module

public import Bost.Criterion.Haar.CompactGreenJulgCompressClass
public import Bost.Criterion.Haar.CompactGreenJulgAveraging
public import Bost.Analytic.HilbertModuleProjectionCountability
public import Bost.Analytic.EquivariantHilbertModuleProjection
public import Bost.KK.Group.CycleEquiv
public import Bost.KK.Group.AddCommGroup
public import Bost.KK.Uniqueness.SelfAdjoint
public import Bost.LocallyCompact.KasparovSelfAdjointNormalization
public import Bost.LocallyCompact.KasparovContinuousOperatorPath

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bost.Criterion.Haar

open Analytic KK.Group KK.Factorization Set

theorem blockCompression_commute {R : Type*} [Ring R] (p x : R) (hp : p*p=p) :
    (p*x*p+(1-p)*x*(1-p))*p=p*(p*x*p+(1-p)*x*(1-p)) := by
  have h₁ : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have h₂ : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  rw [add_mul,mul_add,mul_assoc (p*x) p p,hp,mul_assoc ((1-p)*x) (1-p) p,h₁,mul_zero,add_zero,
    ← mul_assoc p (p*x) p,← mul_assoc p p x,hp,← mul_assoc p ((1-p)*x) (1-p),
    ← mul_assoc p (1-p) x,h₂,zero_mul,zero_mul,add_zero]

theorem starAlgHom_segment_fixed {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    (φ : R →⋆ₐ[ℂ] R) (x y : R) (hx : φ x=x) (hy : φ y=y) (t : ℂ) :
    φ (x+t • (y-x))=x+t • (y-x) := by
  rw [map_add,map_smul,map_sub,hx,hy]

theorem blockCompression_sub {R : Type*} [Ring R] (p x : R) (hp : p*p=p) :
    p*x*p+(1-p)*x*(1-p)-x=(x*p-p*x)*(1-p)-(1-p)*(x*p-p*x) := by
  have h₁ : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have h₂ : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have h₃ : (x*p-p*x)*(1-p)=-(p*x*(1-p)) := by
    rw [sub_mul,mul_assoc x p (1-p),h₁,mul_zero,zero_sub]
  have h₄ : (1-p)*(x*p-p*x)=(1-p)*x*p := by
    rw [mul_sub,← mul_assoc (1-p) p x,h₂,zero_mul,sub_zero,mul_assoc]
  rw [h₃,h₄]
  noncomm_ring

variable {G B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra B]
  {β : IsometricAction ℂ G B}
  (c : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β)

local instance greenEssentialCStar : Fact (Statement.IsCStar ℂ B) := ⟨cstar_isCStar_generic B⟩

local notation "c₀" => c.toKasparovCycle
local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => scalarCycleProjection c₀
local notation "V" => HilbertModule.fixedVectors M P
local notation "hP" => scalarCycleProjection_square c₀
local notation "hs" => scalarCycleProjection_star c₀
local notation "hG" => scalarCycleProjection_equivariant c₀
local notation "N" => HilbertModule.fixedHilbertModule M P
local notation "Ef" => c.E.fixedEquivariantModule P hG

theorem greenScalarFixedRange :
    (V : Set (M).V)=range (P).val := by
  ext x
  constructor
  · intro hx
    exact ⟨x,((M).mem_fixedVectors P x).mp hx⟩
  · rintro ⟨x,rfl⟩
    exact ((M).mem_fixedVectors P _).mpr (congrArg (fun T : D => T.val x) hP)


local notation "q" => (1-P)

def greenBlockOperator : D := P*c.operator*P+q*c.operator*q

theorem greenBlockOperator_commute : Commute (greenBlockOperator c) P :=
  blockCompression_commute P c.operator hP

theorem greenBlockOperator_star (hS : star c.operator=c.operator) :
    star (greenBlockOperator c)=greenBlockOperator c := by
  unfold greenBlockOperator
  simp only [star_add,star_mul,star_sub,star_one,hs,hS]
  simp only [mul_assoc]

theorem greenBlockOperator_equivariant (hInv : ∀ g, c.E.translate g c.operator=c.operator) (g : G) :
    c.E.translate g (greenBlockOperator c)=greenBlockOperator c := by
  let φ := c.E.conjugationStarAlgHom g
  change φ (P*c.operator*P+q*c.operator*q)=_
  simp only [map_add,map_mul,map_sub,map_one]
  change c.E.translate g P*c.E.translate g c.operator*c.E.translate g P+
    (1-c.E.translate g P)*c.E.translate g c.operator*(1-c.E.translate g P)=_
  rw [hG,hInv]
  rfl

theorem greenBlockOperator_odd : c.grading*(greenBlockOperator c)=-(greenBlockOperator c*c.grading) := by
  have h : c.grading*P=P*c.grading := (scalarCycleProjection_grading c₀).eq
  have h' : c.grading*q=q*c.grading := by rw [mul_sub,sub_mul,mul_one,one_mul,h]
  unfold greenBlockOperator
  calc
    _ = P*(c.grading*c.operator)*P+q*(c.grading*c.operator)*q := by
      simp only [mul_add,← mul_assoc,h,h']
    _ = _ := by
      rw [c.operator_odd]
      simp only [add_mul,mul_assoc,← h,← h',neg_add,mul_neg,neg_mul]

def greenBlockDifference : D := greenBlockOperator c-c.operator

theorem greenBlockDifference_compact : (greenBlockDifference c).val ∈ (M).compactOperators := by
  let A := c.operator*P-P*c.operator
  have hA : A.val ∈ (M).compactOperators := c.compact_commutator 1
  have h : greenBlockDifference c = A*q-q*A := blockCompression_sub P c.operator hP
  rw [h]
  exact (M).compactOperators.sub_mem
    ((M).mul_adjointable_mem_compact q hA)
    ((M).adjointable_mul_mem_compact q hA)

theorem greenBlockDifference_odd : c.grading*(greenBlockDifference c)=-(greenBlockDifference c*c.grading) := by
  rw [greenBlockDifference,mul_sub,sub_mul,greenBlockOperator_odd,c.operator_odd]
  abel

theorem greenBlockDifference_left (a : ℂ) :
    c.representation a * (greenBlockDifference c).val ∈ (M).compactOperators :=
  (M).adjointable_mul_mem_compact (KK.Uniqueness.repAdj c₀ a) (greenBlockDifference_compact c)

theorem greenBlockDifference_right (a : ℂ) :
    (greenBlockDifference c).val * c.representation a ∈ (M).compactOperators :=
  (M).mul_adjointable_mem_compact (KK.Uniqueness.repAdj c₀ a) (greenBlockDifference_compact c)

def greenBlockPoint : (c₀).Operator :=
  ⟨c.operator+greenBlockDifference c,(c₀).admissibleOperator_add_locallyCompact (greenBlockDifference c)
    (greenBlockDifference_odd c) (greenBlockDifference_left c) (greenBlockDifference_right c)⟩

theorem greenBlockPoint_val : (greenBlockPoint c).val=greenBlockOperator c := by
  change c.operator+(greenBlockOperator c-c.operator)=greenBlockOperator c
  abel

variable (hInv₀ : ∀ g, c.E.translate g c.operator=c.operator)

def greenBlockCycle : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β :=
  KK.Uniqueness.withOperator c (greenBlockPoint c) (fun a => by
    have h (g : G) : c.E.translateMap g (greenBlockPoint c).val.val = (greenBlockPoint c).val.val := by
      rw [greenBlockPoint_val]
      exact congrArg Subtype.val (greenBlockOperator_equivariant c hInv₀ g)
    simp only [h,sub_self,zero_mul]
    exact continuous_const)

theorem greenBlockCycle_commute :
    Commute (greenBlockCycle c hInv₀).operator (scalarCycleProjection (greenBlockCycle c hInv₀).toKasparovCycle) := by
  change Commute (greenBlockPoint c).val P
  rw [greenBlockPoint_val]
  exact greenBlockOperator_commute c

theorem greenBlockCycle_equivariant (g : G) :
    (greenBlockCycle c hInv₀).E.translate g (greenBlockCycle c hInv₀).operator=(greenBlockCycle c hInv₀).operator := by
  change c.E.translate g (greenBlockPoint c).val=(greenBlockPoint c).val
  rw [greenBlockPoint_val]
  exact greenBlockOperator_equivariant c hInv₀ g

theorem greenBlockCycle_star (hS : star c.operator=c.operator) :
    star (greenBlockCycle c hInv₀).operator=(greenBlockCycle c hInv₀).operator := by
  change star (greenBlockPoint c).val=(greenBlockPoint c).val
  rw [greenBlockPoint_val]
  exact greenBlockOperator_star c hS

open scoped unitInterval

variable [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(I,B)]

def greenBlockHomotopy : ContinuousKasparovHomotopy c (greenBlockCycle c hInv₀) := by
  let p := (c₀).locallyCompactPerturbationPath (greenBlockDifference c)
    (greenBlockDifference_odd c) (greenBlockDifference_left c) (greenBlockDifference_right c)
  have h (a : ℂ) : Continuous fun z : G × I =>
      (c.E.translateMap z.1 (p z.2).val.val-(p z.2).val.val)*c.representation a := by
    have hzero (z : G × I) : c.E.translateMap z.1 (p z.2).val.val=(p z.2).val.val :=
      congrArg Subtype.val (starAlgHom_segment_fixed (c.E.conjugationStarAlgHom z.1) c.operator
        (greenBlockOperator c) (hInv₀ z.1) (greenBlockOperator_equivariant c hInv₀ z.1)
        ((z.2.val:ℝ):ℂ))
    simp only [hzero,sub_self,zero_mul]
    exact continuous_const
  refine ⟨c.realizeContinuousOperatorPath p h,?_,?_⟩
  · change KasparovFiberEvaluation ((c₀).realizeOperatorHomotopy p) 0 c₀
    simpa only [p.source,KasparovCycle.ofOperator_operatorPoint] using (c₀).realizeOperatorEvaluation p 0
  · change KasparovFiberEvaluation ((c₀).realizeOperatorHomotopy p) 1 (greenBlockCycle c hInv₀).toKasparovCycle
    have e := (c₀).realizeOperatorEvaluation p 1
    have hp : p 1 = greenBlockPoint c := p.target
    have hq : (c₀).ofOperator (p 1)=(greenBlockCycle c hInv₀).toKasparovCycle :=
      congrArg (c₀).ofOperator hp
    exact (congrArg (KasparovFiberEvaluation ((c₀).realizeOperatorHomotopy p) 1) hq).mp e


variable (hF : Commute c.operator (scalarCycleProjection c.toKasparovCycle)) (hInv : ∀ g, c.E.translate g c.operator=c.operator)

def greenEssentialOperator : (Ef).hilbert.adjointable :=
  scalarCycleRestrictedOperator c₀ V (HilbertModule.fixedVectors_closed M P)
    (HilbertModule.right_mem_fixedVectors M P) (greenScalarFixedRange c) hF

def greenEssentialGrading : (Ef).hilbert.adjointable :=
  scalarCycleRestrictedGrading c₀ V (HilbertModule.fixedVectors_closed M P)
    (HilbertModule.right_mem_fixedVectors M P) (greenScalarFixedRange c)

local notation "F" => greenEssentialOperator c hF
local notation "Γ" => greenEssentialGrading c

omit [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(↑I, B)] in
theorem greenEssentialOperator_val (x : (N).V) : ((F).val x).val=c.operator.val x.val := rfl

omit [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(↑I, B)] in
theorem greenEssentialGrading_val (x : (N).V) : ((Γ).val x).val=c.grading.val x.val := rfl

omit [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(↑I, B)] in
include hInv in
theorem greenEssentialOperator_equivariant (g : G) : (Ef).translate g F=F := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change c.E.act g (c.operator.val (c.E.act g⁻¹ x.val))=c.operator.val x.val
  exact congrArg (fun T : D => T.val x.val) (hInv g)

omit [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(↑I, B)] in
theorem greenEssentialGrading_equivariant (g : G) : (Ef).translate g Γ=Γ := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change c.E.act g (c.grading.val (c.E.act g⁻¹ x.val))=c.grading.val x.val
  exact congrArg (fun T : D => T.val x.val) (c.grading_equivariant g)

include hInv in
def greenEssentialCycle : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β where
  toKasparovCycle :=
    { E := Ef
      countablyGenerated := (M).fixedHilbertModule_countablyGenerated P hP c.countablyGenerated
      grading := Γ
      grading_star := by
        unfold greenEssentialGrading scalarCycleRestrictedGrading
        rw [(M).closedModuleRestrict_star]
        exact Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (congrArg (fun T : D => T.val x.val) c.grading_star))
      grading_square := by
        apply Subtype.ext
        ext x
        apply Subtype.ext
        exact congrArg (fun T : D => T.val x.val) c.grading_square
      grading_equivariant := greenEssentialGrading_equivariant c
      representation :=
        { toFun := fun a => a • 1
          map_zero' := zero_smul _ _
          map_add' _ _ := add_smul _ _ _
          map_mul' a b := by rw [smul_mul_smul_comm,mul_one]
          map_smul' a b := by rw [smul_smul]; rfl }
      representation_star a := by
        intro x y
        change (N).inner (a • x) y=(N).inner x (star a • y)
        rw [(N).inner_smul_left,(N).inner_smul]
      representation_bound a := by
        change ‖a • (1 : (N).V →L[ℂ] (N).V)‖≤‖a‖
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg a) ContinuousLinearMap.norm_id_le
      representation_even a := by
        change _ * (a • (1 : (N).V →L[ℂ] (N).V))=(a • (1 : (N).V →L[ℂ] (N).V))*_
        rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
      representation_equivariant g a := by
        apply ContinuousLinearMap.ext
        intro x
        change (Ef).act g (a • (Ef).act g⁻¹ x)=a • x
        rw [map_smul,(Ef).act_inv]
      operator := F
      operator_odd := by
        apply Subtype.ext
        ext x
        apply Subtype.ext
        exact congrArg (fun T : D => T.val x.val) c.operator_odd
      compact_commutator a := by
        change _ * (a • 1) - (a • 1) * _ ∈ (N).compactOperators
        rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul,sub_self]
        exact (N).compactOperators.zero_mem
      compact_square a := by
        change ((_ : (N).V →L[ℂ] (N).V)*_ -1) * (a • 1) ∈ (N).compactOperators
        rw [mul_smul_comm,mul_one]
        exact (N).compactOperators.smul_mem a
          (scalarRestrictedOperator_square_compact c₀ V ((M).fixedVectors_closed P)
            ((M).right_mem_fixedVectors P) (greenScalarFixedRange c) hF)
      compact_adjoint a := by
        change ((_ : (N).V →L[ℂ] (N).V)-_) * (a • 1) ∈ (N).compactOperators
        rw [mul_smul_comm,mul_one]
        exact (N).compactOperators.smul_mem a
          (scalarRestrictedOperator_adjoint_compact c₀ V ((M).fixedVectors_closed P)
            ((M).right_mem_fixedVectors P) (greenScalarFixedRange c) hF)
      compact_equivariance g a := by
        have h : (Ef).translateMap g (F).val=(F).val :=
          congrArg Subtype.val (greenEssentialOperator_equivariant c hF hInv g)
        rw [h,sub_self,zero_mul]
        exact zero_mem _ }
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := by
    let : c.E.StronglyContinuous := c.continuous_module
    exact inferInstanceAs (Ef).StronglyContinuous
  continuous_equivariance_defect := fun a => by
    have h (g : G) : (Ef).translateMap g (F).val=(F).val :=
      congrArg Subtype.val (greenEssentialOperator_equivariant c hF hInv g)
    simp only [h,sub_self,zero_mul]
    exact continuous_const

omit [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(↑I, B)] in
theorem greenEssentialCycle_unital : (greenEssentialCycle c hF hInv).representation 1=1 := one_smul _ _

omit [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(↑I, B)] in
theorem greenEssentialCycle_equivariant (g : G) :
    (greenEssentialCycle c hF hInv).E.translate g (greenEssentialCycle c hF hInv).operator=
      (greenEssentialCycle c hF hInv).operator := greenEssentialOperator_equivariant c hF hInv g

omit [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(↑I, B)] in
theorem greenEssentialCycle_star (hS : star c.operator=c.operator) :
    star (greenEssentialCycle c hF hInv).operator=(greenEssentialCycle c hF hInv).operator := by
  change star F=F
  unfold greenEssentialOperator scalarCycleRestrictedOperator
  rw [(M).closedModuleRestrict_star]
  exact Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (congrArg (fun T : D => T.val x.val) hS))


local notation "Vq" => HilbertModule.complementRange M P
local notation "K" => HilbertModule.complementModule M P hP

omit [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(↑I, B)] in
theorem greenComplement_invariant (g : G) (x : Vq) : c.E.act g x.val ∈ Vq := by
  obtain ⟨y,hy⟩ := x.property
  refine ⟨c.E.act g y,?_⟩
  have hp := c.E.projection_commutes_action P hG g y
  change c.E.act g y-(P).val (c.E.act g y)=c.E.act g x.val
  rw [hp,← map_sub,← hy]
  rfl

def greenComplementEquivariant : EquivariantHilbertModule β where
  hilbert := K
  act g :=
    { toLinearEquiv :=
        { toFun := fun x => ⟨c.E.act g x.val,greenComplement_invariant c g x⟩
          invFun := fun x => ⟨c.E.act g⁻¹ x.val,greenComplement_invariant c g⁻¹ x⟩
          left_inv x := Subtype.ext (by
            change c.E.act g⁻¹ (c.E.act g x.val)=x.val
            rw [← c.E.act_mul,inv_mul_cancel,c.E.act_one])
          right_inv x := Subtype.ext (c.E.act_inv g x.val)
          map_add' x y := Subtype.ext ((c.E.act g).map_add x.val y.val)
          map_smul' r x := Subtype.ext ((c.E.act g).map_smul r x.val) }
      norm_map' x := (c.E.act g).norm_map x.val }
  act_one x := Subtype.ext (c.E.act_one x.val)
  act_mul g h x := Subtype.ext (c.E.act_mul g h x.val)
  act_right g x b := Subtype.ext (c.E.act_right g x.val b)
  act_inner g x y := c.E.act_inner g x.val y.val

local notation "Ec" => greenComplementEquivariant c

abbrev greenComplementOperator : (Ec).hilbert.adjointable :=
  (M).closedModuleRestrict (Vq) ((M).complementRange_closed P hP) ((M).complementRange_right P)
    q ((M).projectionComplement_star P hs) ((M).complementRange_eq P)
    c.operator ((Commute.one_right _).sub_right hF)

abbrev greenComplementGrading : (Ec).hilbert.adjointable :=
  (M).closedModuleRestrict (Vq) ((M).complementRange_closed P hP) ((M).complementRange_right P)
    q ((M).projectionComplement_star P hs) ((M).complementRange_eq P)
    c.grading ((Commute.one_right _).sub_right (scalarCycleProjection_grading c₀))

def greenComplementCycle : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β where
  toKasparovCycle :=
    { E := Ec
      countablyGenerated := (M).closedModuleProject_countablyGenerated (Vq) ((M).complementRange_closed P hP)
        ((M).complementRange_right P) q ((M).projectionComplement_square P hP)
        ((M).complementRange_eq P) c.countablyGenerated
      grading := greenComplementGrading c
      grading_star := by
        rw [(M).closedModuleRestrict_star]
        exact Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (congrArg (fun T : D => T.val x.val) c.grading_star))
      grading_square := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext
        (congrArg (fun T : D => T.val x.val) c.grading_square))
      grading_equivariant g := by
        apply Subtype.ext
        ext x
        apply Subtype.ext
        exact congrArg (fun T : D => T.val x.val) (c.grading_equivariant g)
      representation := 0
      representation_star _ x y := by
        change (K).inner 0 y=(K).inner x 0
        rw [(K).inner_zero_left,(K).inner_zero_right]
      representation_bound _ := by simp
      representation_even _ := by simp
      representation_equivariant g _ := ((Ec).translateMap g).map_zero
      operator := greenComplementOperator c hF
      operator_odd := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext
        (congrArg (fun T : D => T.val x.val) c.operator_odd))
      compact_commutator _ := by simp
      compact_square _ := by simp
      compact_adjoint _ := by simp
      compact_equivariance _ _ := by simp }
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := ⟨fun x => (c.continuous_module.continuous_orbit x.val).subtype_mk _⟩
  continuous_equivariance_defect a := by
    change Continuous (fun g => ((Ec).translateMap g (greenComplementOperator c hF).val-
      (greenComplementOperator c hF).val)*0)
    simp only [mul_zero]
    exact continuous_const

omit [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(↑I, B)] in
theorem greenComplementCycle_degenerate : (greenComplementCycle c hF).toKasparovCycle.Degenerate := by
  refine ⟨?_,?_,?_,?_⟩
  · intro _
    change _*0=0*_
    rw [mul_zero,zero_mul]
  · intro _
    change _*0=0
    rw [mul_zero]
  · intro _
    change _*0=0
    rw [mul_zero]
  · intro _ _
    change _*0=0
    rw [mul_zero]

local notation "J" => HilbertModule.closedModuleSumIso M V (HilbertModule.fixedVectors_closed M P)
  (HilbertModule.right_mem_fixedVectors M P) P hP hs (greenScalarFixedRange c)

def greenEssentialSumEquiv : CycleEquiv
    (sumCycle (greenEssentialCycle c hF hInv).toKasparovCycle (greenComplementCycle c hF).toKasparovCycle) c₀ where
  map := (J).toContinuousLinearEquiv
  right x b := KK.Uniqueness.right_of_inner (J) ((M).closedModuleSum_inner V
    ((M).fixedVectors_closed P) ((M).right_mem_fixedVectors P) P hP hs (greenScalarFixedRange c)) x b
  inner x y := (M).closedModuleSum_inner V ((M).fixedVectors_closed P) ((M).right_mem_fixedVectors P)
    P hP hs (greenScalarFixedRange c) x y
  action g x := by
    change c.E.act g x.1.val+c.E.act g x.2.val=c.E.act g (x.1.val+x.2.val)
    rw [map_add]
  grading x := by
    change c.grading.val x.1.val+c.grading.val x.2.val=c.grading.val (x.1.val+x.2.val)
    rw [map_add]
  representation a x := by
    change a • x.1.val+0=c.representation a (x.1.val+x.2.val)
    rw [add_zero,scalarCycleRepresentation,smul_apply,map_add]
    have hx : (P).val x.1.val=x.1.val := ((M).mem_fixedVectors P x.1.val).mp x.1.property
    obtain ⟨y,hy⟩ := x.2.property
    have hz : (P).val x.2.val=0 := by
      rw [← hy]
      have hzero : P*q=0 := by rw [mul_sub,mul_one,hP,sub_self]
      exact congrArg (fun T : D => T.val y) hzero
    rw [hx,hz,add_zero]
  operator x := by
    change c.operator.val x.1.val+c.operator.val x.2.val=c.operator.val (x.1.val+x.2.val)
    rw [map_add]

variable [Fact (Statement.IsCStar ℂ B)]

omit [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(↑I, B)] in
theorem greenEssentialClass :
    (Quotient.mk _ (greenEssentialCycle c hF hInv) : ContinuousKasparovHomotopyClasses
      (IsometricAction.trivial : IsometricAction ℂ G ℂ) β) = Quotient.mk _ c := by
  let : (IsometricAction.trivial : IsometricAction ℂ G ℂ).StronglyContinuous := c.continuous_domain
  let : β.StronglyContinuous := c.continuous_codomain
  let : AddCommGroup (ContinuousKasparovHomotopyClasses
      (IsometricAction.trivial : IsometricAction ℂ G ℂ) β) :=
    instAddCommGroup IsometricAction.trivial β
  have hz : (Quotient.mk _ (greenComplementCycle c hF) : ContinuousKasparovHomotopyClasses
      (IsometricAction.trivial : IsometricAction ℂ G ℂ) β)=0 :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨degenerateHomotopy _ (greenComplementCycle_degenerate c hF)⟩)
  have h := CycleEquiv.mk_eq
    (c := sumCycleC (greenEssentialCycle c hF hInv) (greenComplementCycle c hF)) (d := c)
    (greenEssentialSumEquiv c hF hInv)
  change (Quotient.mk _ (greenEssentialCycle c hF hInv) : ContinuousKasparovHomotopyClasses
      (IsometricAction.trivial : IsometricAction ℂ G ℂ) β) +
    Quotient.mk _ (greenComplementCycle c hF)=Quotient.mk _ c at h
  rw [hz,add_zero] at h
  exact h


end Bost.Criterion.Haar
