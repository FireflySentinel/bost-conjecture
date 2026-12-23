module

public import Bost.Amenable.HigsonKasparovOddSuspensionOperator

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.Group Bost.KK.Suspension Bost.Statement ContinuousLinearMap
open Set Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.OddSuspension

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G]
  {A : Type u} {B : Type w} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [Fact (IsCStar ℂ B)] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

structure OddCycle (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) where
  E : EquivariantHilbertModule.{w} β
  countablyGenerated : E.hilbert.CountablyGenerated
  representation : A →ₙₐ[ℂ] (E.hilbert.V →L[ℂ] E.hilbert.V)
  representation_star (a : A) : E.hilbert.IsAdjoint (representation a) (representation (star a))
  representation_bound (a : A) : ‖representation a‖ ≤ ‖a‖
  representation_equivariant (g : G) (a : A) : E.translateMap g (representation a) = representation (α g a)
  operator : E.hilbert.adjointable
  operator_star : star operator = operator
  compact_commutator (a : A) :
    (operator.val * representation a - representation a * operator.val) ∈ E.hilbert.compactOperators
  compact_square (a : A) :
    ((operator.val * operator.val - 1) * representation a) ∈ E.hilbert.compactOperators
  compact_equivariance (g : G) (a : A) :
    ((E.translateMap g operator.val - operator.val) * representation a) ∈ E.hilbert.compactOperators
  continuous_domain : α.StronglyContinuous
  continuous_codomain : β.StronglyContinuous
  continuous_module : E.StronglyContinuous
  continuous_equivariance_defect (a : A) :
    Continuous (fun g => (E.translateMap g operator.val-operator.val)*representation a)

variable (c : OddCycle α β)
local notation "M" => c.E.hilbert
local notation "D" => sumModule (M) (M)
local notation "U" => sumEquivariant c.E c.E
local notation "F" => c.operator
local notation "Y" => openCube 1

def diagonalRep : A →ₙₐ[ℂ] ((D).V →L[ℂ] (D).V) :=
  ((diagAlgHom (M) (M)).toNonUnitalAlgHom).comp
    { toFun := fun a => (c.representation a,c.representation a)
      map_zero' := Prod.ext (map_zero _) (map_zero _)
      map_mul' a b := Prod.ext (map_mul c.representation a b) (map_mul c.representation a b)
      map_add' a b := Prod.ext (map_add c.representation a b) (map_add c.representation a b)
      map_smul' r a := Prod.ext (map_smul c.representation r a) (map_smul c.representation r a) }

theorem diagonalRep_apply (a : A) (z : (D).V) :
    diagonalRep c a z=sumMk (M) (M) (c.representation a z.1) (c.representation a z.2) := rfl

theorem diagonalRep_adjoint (a : A) : (D).IsAdjoint (diagonalRep c a) (diagonalRep c (star a)) :=
  diagOp_isAdjoint (M) (M) (c.representation_star a) (c.representation_star a)

theorem diagonalRep_norm (a : A) : ‖diagonalRep c a‖ ≤ ‖a‖ := by
  let R : (M).adjointable := ⟨c.representation a,c.representation (star a),c.representation_star a⟩
  change ‖(diagAdj (M) (M)) (R,R)‖ ≤ ‖a‖
  exact norm_diagAdj_le (M) (M) (R,R) (c.representation_bound a) (c.representation_bound a)

theorem diagonalRep_grade (a : A) :
    (pairGrade (M)).val*diagonalRep c a=diagonalRep c a*(pairGrade (M)).val := by
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · rfl
  · change -(c.representation a z.2)=c.representation a (-z.2)
    rw [map_neg]

theorem diagonalRep_translate (g : G) (a : A) :
    (U).translateMap g (diagonalRep c a)=diagonalRep c (α g a) := by
  change (U).translateMap g (diagOp (M) (M) (c.representation a) (c.representation a))=_
  rw [sumEquivariant_translateMap_diagOp,c.representation_equivariant]
  rfl

theorem pairGrade_translate (g : G) :
    (U).translate g (pairGrade (M))=pairGrade (M) := by
  apply Subtype.ext
  change (U).translateMap g (diagOp (M) (M) 1 (-1))=diagOp (M) (M) 1 (-1)
  rw [sumEquivariant_translateMap_diagOp]
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · exact c.E.act_inv g z.1
  · change c.E.act g (-(c.E.act g⁻¹ z.2))= -z.2
    rw [map_neg,c.E.act_inv]

theorem pairImag_translate (g : G) :
    (U).translateMap g (pairImag (M)).val=(pairImag (M)).val := by
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · change c.E.act g (Complex.I • (c.E.act g⁻¹ z.2))=Complex.I • z.2
    rw [map_smul,c.E.act_inv]
  · change c.E.act g (Complex.I • (-c.E.act g⁻¹ z.1))=Complex.I • (-z.1)
    rw [map_smul,map_neg,c.E.act_inv]

theorem pairImag_commutes (a : A) :
    (pairImag (M)).val * diagonalRep c a=diagonalRep c a * (pairImag (M)).val := by
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · change Complex.I • c.representation a z.2 = c.representation a (Complex.I • z.2)
    exact (map_smul _ _ _).symm
  · change Complex.I • (-c.representation a z.1)=c.representation a (Complex.I • (-z.1))
    rw [map_smul,map_neg]

def antiDiag (T : (M).V →L[ℂ] (M).V) : (D).V →L[ℂ] (D).V :=
  (diagOp (M) (M) T T).comp (swapAdj (M)).val

theorem antiDiag_memCompact (T : (M).V →L[ℂ] (M).V) (hT : T ∈ (M).compactOperators) :
    antiDiag c T ∈ (D).compactOperators :=
  (D).mul_adjointable_mem_compact (swapAdj (M)) (diagOp_mem_compact (M) (M) hT hT)

def antiDiagCLM : ((M).V →L[ℂ] (M).V) →L[ℂ] ((D).V →L[ℂ] (D).V) :=
  (((ContinuousLinearMap.mul ℂ ((D).V →L[ℂ] (D).V)).flip (swapAdj (M)).val).comp
    ((diagOpCLM (M) (M)).comp
      ((ContinuousLinearMap.id ℂ ((M).V →L[ℂ] (M).V)).prod
        (ContinuousLinearMap.id ℂ ((M).V →L[ℂ] (M).V)))))

theorem pairReal_commutator (a : A) :
    (pairReal (M) (F)).val * diagonalRep c a-diagonalRep c a * (pairReal (M) (F)).val =
      antiDiag c ((F).val*c.representation a-c.representation a*(F).val) :=
  ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl

theorem pairReal_equivariance_defect (g : G) (a : A) :
    ((U).translateMap g (pairReal (M) (F)).val-(pairReal (M) (F)).val)*diagonalRep c a =
      antiDiag c ((c.E.translateMap g (F).val-(F).val)*c.representation a) :=
  ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl

theorem pairReal_rep_square (a : A) :
    ((pairReal (M) (F)).val*(pairReal (M) (F)).val-1)*diagonalRep c a ∈ (D).compactOperators := by
  have he :
      ((pairReal (M) (F)).val*(pairReal (M) (F)).val-1)*diagonalRep c a =
        diagOp (M) (M) (((F).val*(F).val-1)*c.representation a)
          (((F).val*(F).val-1)*c.representation a) :=
    ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl
  rw [he]
  exact diagOp_mem_compact (M) (M) (c.compact_square a) (c.compact_square a)

theorem doubledStronglyContinuous : (U).StronglyContinuous where
  continuous_orbit z :=
    (sumCoordL (M) (M)).symm.continuous.comp
      ((c.continuous_module.continuous_orbit z.1).prodMk (c.continuous_module.continuous_orbit z.2))

abbrev doubledSuspensionModule : EquivariantHilbertModule (suspensionAction β 1) :=
  c0Equivariant (Fact.out : IsCStar ℂ B) U Y (suspensionAction β 1) fun _ _ _ => rfl

def operatorFunction : Y → (D).V →L[ℂ] (D).V := fun t => (suspendedOperatorAt (M) (F) t).val

theorem continuous_operatorFunction : Continuous (operatorFunction c) := by
  change Continuous (fun t : Y => cosineWeight t • (pairReal (M) (F)).val+
    sineWeight t • (pairImag (M)).val)
  exact ((cosineWeight.continuous.smul continuous_const).add
    (sineWeight.continuous.smul continuous_const))

theorem norm_operatorFunction (t : Y) :
    ‖operatorFunction c t‖ ≤ ‖(pairReal (M) (F)).val‖+‖(pairImag (M)).val‖ := by
  change ‖cosineWeight t • (pairReal (M) (F)).val+sineWeight t • (pairImag (M)).val‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (norm_cosineWeight_le t))
    (mul_le_of_le_one_left (norm_nonneg _) (by rw [sineWeight_apply,Complex.norm_real]; exact norm_cubeSine_le t.val))

def operatorBCF : Y →ᵇ ((D).V →L[ℂ] (D).V) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (operatorFunction c) (continuous_operatorFunction c)
    _ (norm_operatorFunction c)

def suspendedOperator : (doubledSuspensionModule c).hilbert.adjointable :=
  ⟨field (operatorBCF c),field (operatorBCF c),
    isAdjoint_field (Fact.out : IsCStar ℂ B) fun t => by
      change (D).IsAdjoint (suspendedOperatorAt (M) (F) t).val
        (suspendedOperatorAt (M) (F) t).val
      have h := (D).isAdjoint_star (suspendedOperatorAt (M) (F) t)
      rw [suspendedOperatorAt_star (M) (F) c.operator_star t] at h
      exact h⟩

def suspendedGrade : (doubledSuspensionModule c).hilbert.adjointable :=
  constHom (Fact.out : IsCStar ℂ B) (D) Y (pairGrade (M))

theorem suspendedOperator_apply (z : (doubledSuspensionModule c).hilbert.V) (t : Y) :
    (suspendedOperator c).val z t=(suspendedOperatorAt (M) (F) t).val (z t) := rfl

local instance suspendedAdjointableStar : StarRing (doubledSuspensionModule c).hilbert.adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _

theorem suspendedOperator_selfAdjoint :
    star (suspendedOperator c)=suspendedOperator c := by
  apply Subtype.ext
  exact ((doubledSuspensionModule c).hilbert.isAdjoint_star (suspendedOperator c)).unique
    (isAdjoint_field (Fact.out : IsCStar ℂ B) (T:=operatorBCF c) (S:=operatorBCF c) fun t => by
      change (D).IsAdjoint (suspendedOperatorAt (M) (F) t).val
        (suspendedOperatorAt (M) (F) t).val
      have h := (D).isAdjoint_star (suspendedOperatorAt (M) (F) t)
      rw [suspendedOperatorAt_star (M) (F) c.operator_star t] at h
      exact h)

def suspendedRep : A →ₙₐ[ℂ]
    ((doubledSuspensionModule c).hilbert.V →L[ℂ] (doubledSuspensionModule c).hilbert.V) where
  toFun a := constField (diagonalRep c a)
  map_zero' := ContinuousLinearMap.ext fun z => ZeroAtInftyContinuousMap.ext fun t => by
    change diagonalRep c 0 (z t)=0
    rw [map_zero,zero_apply]
  map_add' a b := ContinuousLinearMap.ext fun z => ZeroAtInftyContinuousMap.ext fun t => by
    change diagonalRep c (a+b) (z t)=diagonalRep c a (z t)+diagonalRep c b (z t)
    rw [map_add,add_apply]
  map_mul' a b := ContinuousLinearMap.ext fun z => ZeroAtInftyContinuousMap.ext fun t => by
    change diagonalRep c (a*b) (z t)=diagonalRep c a (diagonalRep c b (z t))
    rw [map_mul,mul_apply_eq_comp]
  map_smul' r a := ContinuousLinearMap.ext fun z => ZeroAtInftyContinuousMap.ext fun t => by
    change diagonalRep c (r • a) (z t)=r • diagonalRep c a (z t)
    rw [map_smul,smul_apply]

theorem suspendedRep_apply (a : A) (z : (doubledSuspensionModule c).hilbert.V) (t : Y) :
    suspendedRep c a z t=diagonalRep c a (z t) := rfl

theorem norm_suspendedRep (a : A) : ‖suspendedRep c a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  change ‖diagonalRep c a (z t)‖ ≤ _
  exact ((diagonalRep c a).le_opNorm _).trans (mul_le_mul (diagonalRep_norm c a)
    (z.toBCF.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

theorem suspendedCommuteDefect (a : A) :
    (suspendedOperator c).val * suspendedRep c a-suspendedRep c a*(suspendedOperator c).val =
      field (toBCFCLM (𝕜:=ℂ)
        (weighted cosineWeight (antiDiag c ((F).val*c.representation a-c.representation a*(F).val)))) := by
  apply ContinuousLinearMap.ext
  intro z
  apply ZeroAtInftyContinuousMap.ext
  intro t
  have he : (suspendedOperatorAt (M) (F) t).val * diagonalRep c a-
      diagonalRep c a*(suspendedOperatorAt (M) (F) t).val =
        cosineWeight t • antiDiag c ((F).val*c.representation a-c.representation a*(F).val) := by
    change (cosineWeight t • (pairReal (M) (F)).val+sineWeight t • (pairImag (M)).val)*diagonalRep c a-
      diagonalRep c a*(cosineWeight t • (pairReal (M) (F)).val+sineWeight t • (pairImag (M)).val)=_
    rw [add_mul,mul_add]
    simp only [smul_mul_assoc,mul_smul_comm]
    rw [pairImag_commutes,add_sub_add_right_eq_sub,← smul_sub,pairReal_commutator]
  exact congrArg (fun T : (D).V →L[ℂ] (D).V => T (z t)) he

theorem suspendedSquareDefect (a : A) :
    ((suspendedOperator c).val*(suspendedOperator c).val-1)*suspendedRep c a =
      field (toBCFCLM (𝕜:=ℂ) (weighted (cosineWeight*cosineWeight)
        (((pairReal (M) (F)).val*(pairReal (M) (F)).val-1)*diagonalRep c a))) := by
  apply ContinuousLinearMap.ext
  intro z
  apply ZeroAtInftyContinuousMap.ext
  intro t
  have h := congrArg Subtype.val (suspendedOperatorAt_square (M) (F) t)
  change (suspendedOperatorAt (M) (F) t).val*(suspendedOperatorAt (M) (F) t).val-1 =
    (cosineWeight t)^2 • ((pairReal (M) (F)).val*(pairReal (M) (F)).val-1) at h
  have he : ((suspendedOperatorAt (M) (F) t).val*(suspendedOperatorAt (M) (F) t).val-1)*
      diagonalRep c a =
      (cosineWeight t*cosineWeight t) •
        (((pairReal (M) (F)).val*(pairReal (M) (F)).val-1)*diagonalRep c a) := by
    rw [h,smul_mul_assoc,pow_two]
  exact congrArg (fun T : (D).V →L[ℂ] (D).V => T (z t)) he

def equivarianceDefect (g : G) (a : A) : (D).V →L[ℂ] (D).V :=
  antiDiag c ((c.E.translateMap g (F).val-(F).val)*c.representation a)

theorem suspendedEquivarianceDefect (g : G) (a : A) :
    ((doubledSuspensionModule c).translateMap g (suspendedOperator c).val-(suspendedOperator c).val)*
      suspendedRep c a =
      field (toBCFCLM (𝕜:=ℂ) (weighted cosineWeight (equivarianceDefect c g a))) := by
  apply ContinuousLinearMap.ext
  intro z
  apply ZeroAtInftyContinuousMap.ext
  intro t
  have hT : (U).translateMap g (suspendedOperatorAt (M) (F) t).val =
      cosineWeight t • (U).translateMap g (pairReal (M) (F)).val+
        sineWeight t • (U).translateMap g (pairImag (M)).val := by
    change (U).translateMap g (cosineWeight t • (pairReal (M) (F)).val+
      sineWeight t • (pairImag (M)).val)=_
    rw [map_add,map_smul,map_smul]
  have he : ((U).translateMap g (suspendedOperatorAt (M) (F) t).val-
      (suspendedOperatorAt (M) (F) t).val)*diagonalRep c a =
      cosineWeight t • equivarianceDefect c g a := by
    rw [hT,pairImag_translate]
    change (cosineWeight t • (U).translateMap g (pairReal (M) (F)).val+
      sineWeight t • (pairImag (M)).val-
      (cosineWeight t • (pairReal (M) (F)).val+sineWeight t • (pairImag (M)).val))*
        diagonalRep c a = _
    rw [add_sub_add_right_eq_sub,← smul_sub,smul_mul_assoc,pairReal_equivariance_defect]
    rfl
  exact congrArg (fun T : (D).V →L[ℂ] (D).V => T (z t)) he

def weightedFieldCLM (f : C₀(Y,ℂ)) :
    ((D).V →L[ℂ] (D).V) →L[ℂ] ((doubledSuspensionModule c).hilbert.V →L[ℂ]
      (doubledSuspensionModule c).hilbert.V) :=
  fieldCLM.comp (toBCFCLM.comp
    (({ toFun := weighted f
        map_add' v w := ZeroAtInftyContinuousMap.ext fun t => smul_add (f t) v w
        map_smul' r v := ZeroAtInftyContinuousMap.ext fun t => smul_comm (f t) r v } :
      ((D).V →L[ℂ] (D).V) →ₗ[ℂ] C₀(Y,((D).V →L[ℂ] (D).V))).mkContinuous
      ‖f‖ (fun T => (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => by
        change ‖f t • T‖ ≤ _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (f.toBCF.norm_coe_le_norm t) (norm_nonneg _))))

def toSuspensionCycle : ContinuousKasparovCycle α (suspensionAction β 1) where
  E := doubledSuspensionModule c
  countablyGenerated := Bost.KK.Suspension.countablyGenerated (Fact.out : IsCStar ℂ B)
    (sum_countablyGenerated c.countablyGenerated c.countablyGenerated)
  grading := suspendedGrade c
  grading_star := by rw [suspendedGrade,← map_star,pairGrade_star]
  grading_square := by rw [suspendedGrade,← map_mul,pairGrade_square,map_one]
  grading_equivariant g := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    apply ZeroAtInftyContinuousMap.ext
    intro t
    exact congrArg (fun a : (D).adjointable => a.val (z t)) (pairGrade_translate c g)
  representation := suspendedRep c
  representation_star a := isAdjoint_field (Fact.out : IsCStar ℂ B) fun _ => diagonalRep_adjoint c a
  representation_bound := norm_suspendedRep c
  representation_even a := by
    apply ContinuousLinearMap.ext
    intro z
    apply ZeroAtInftyContinuousMap.ext
    intro t
    exact congrArg (fun T : (D).V →L[ℂ] (D).V => T (z t)) (diagonalRep_grade c a)
  representation_equivariant g a := by
    apply ContinuousLinearMap.ext
    intro z
    apply ZeroAtInftyContinuousMap.ext
    intro t
    exact congrArg (fun T : (D).V →L[ℂ] (D).V => T (z t)) (diagonalRep_translate c g a)
  operator := suspendedOperator c
  operator_odd := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    apply ZeroAtInftyContinuousMap.ext
    intro t
    exact congrArg (fun a : (D).adjointable => a.val (z t))
      (suspendedOperatorAt_odd (M) (F) t)
  compact_commutator a := by
    rw [suspendedCommuteDefect]
    apply field_mem_compact (Fact.out : IsCStar ℂ B)
    intro t
    exact Submodule.smul_mem _ (cosineWeight t) (antiDiag_memCompact c _ (c.compact_commutator a))
  compact_square a := by
    rw [suspendedSquareDefect]
    apply field_mem_compact (Fact.out : IsCStar ℂ B)
    intro t
    exact Submodule.smul_mem _ ((cosineWeight*cosineWeight) t) (pairReal_rep_square c a)
  compact_adjoint a := by
    rw [suspendedOperator_selfAdjoint,sub_self,zero_mul]
    exact Submodule.zero_mem _
  compact_equivariance g a := by
    rw [suspendedEquivarianceDefect]
    apply field_mem_compact (Fact.out : IsCStar ℂ B)
    intro t
    exact Submodule.smul_mem _ (cosineWeight t) (antiDiag_memCompact c _ (c.compact_equivariance g a))
  continuous_domain := c.continuous_domain
  continuous_codomain := by
    let := c.continuous_codomain
    infer_instance
  continuous_module := by
    let := doubledStronglyContinuous c
    exact c0Equivariant_stronglyContinuous (Fact.out : IsCStar ℂ B) U Y
      (suspensionAction β 1) fun _ _ _ => rfl
  continuous_equivariance_defect a := by
    exact ((weightedFieldCLM c cosineWeight).continuous.comp
      ((antiDiagCLM c).continuous.comp (c.continuous_equivariance_defect a))).congr
        fun g => (suspendedEquivarianceDefect c g a).symm

end Bost.Amenable.HigsonKasparov.OddSuspension
