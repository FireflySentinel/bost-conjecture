module

public import Bost.KK.Descent.Factorization.CycleAlgebraBasic

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "A" => cycleAlgebra c hc
local notation "B" => compact (Matrix2.E X)
local notation "P" => evenProjection c

set_option backward.isDefEq.respectTransparency false

local instance cycleCompressionCoreFactIsCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleCompressionCoreNormedAlgebraReal : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleCompressionCoreStarModuleReal : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

private theorem left_matrixEntry {R C : Type*} [Ring R] [StarRing R] [NonUnitalRing C] [StarRing C]
    (d : MatrixPair (R:=R) (C:=C)) (i j : Fin 2) (a : C) :
    d.p*d.matrixEntry i j a = d.matrixEntry i j (if i=0 then a else 0) := by
  fin_cases i <;> simp [MatrixPair.matrixEntry,MatrixPair.projection,← mul_assoc,d.p_sq,mul_sub]

private theorem right_matrixEntry {R C : Type*} [Ring R] [StarRing R] [NonUnitalRing C] [StarRing C]
    (d : MatrixPair (R:=R) (C:=C)) (i j : Fin 2) (a : C) :
    d.matrixEntry i j a*d.p = d.matrixEntry i j (if j=0 then a else 0) := by
  have h := congrArg star (left_matrixEntry d j i (star a))
  simp only [star_mul,d.matrixEntry_star,star_star,d.p_star] at h
  by_cases hj : j=0
  · simpa only [ite_eq_left hj,star_star] using h
  · simpa [hj,MatrixPair.matrixEntry] using h

include hc in
theorem q_liftMatrix_left (a : B) :
    q c (liftMatrix c (Matrix2.leftProjection X a)) = q c P * q c (liftMatrix c a) := by
  rw [quotient_liftMatrix c hc (Matrix2.leftProjection X a),quotient_liftMatrix c hc a]
  simp only [Matrix2.entry_leftProjection,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (left_matrixEntry (quotientPair c hc) i j _).symm

include hc in
theorem q_liftMatrix_right (a : B) :
    q c (liftMatrix c (Matrix2.rightProjection X a)) = q c (liftMatrix c a) * q c P := by
  rw [quotient_liftMatrix c hc (Matrix2.rightProjection X a),quotient_liftMatrix c hc a]
  simp only [Matrix2.entry_rightProjection,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (right_matrixEntry (quotientPair c hc) i j _).symm

theorem evenProjection_norm_le : ‖P‖ ≤ 1 := by
  have h : ‖P‖*‖P‖=‖P‖ := by
    rw [← CStarRing.norm_star_mul_self,evenProjection_star,evenProjection_sq]
  nlinarith [norm_nonneg P]

def cycleLeft (a : A) : A := ⟨(Matrix2.leftProjection X a.val.1,P*a.val.2), by
  change q c (P*a.val.2)=q c (liftMatrix c (Matrix2.leftProjection X a.val.1))
  have ha : q c a.val.2 = q c (liftMatrix c a.val.1) := a.property
  rw [map_mul,ha,q_liftMatrix_left c hc]⟩

def cycleRight (a : A) : A := ⟨(Matrix2.rightProjection X a.val.1,a.val.2*P), by
  change q c (a.val.2*P)=q c (liftMatrix c (Matrix2.rightProjection X a.val.1))
  have ha : q c a.val.2 = q c (liftMatrix c a.val.1) := a.property
  rw [map_mul,ha,q_liftMatrix_right c hc]⟩

theorem cycleLeft_norm (a : A) : ‖cycleLeft c hc a‖ ≤ ‖a‖ := by
  change max ‖(Matrix2.projection X)*(a.val.1).val‖ ‖P*a.val.2‖ ≤ max ‖a.val.1‖ ‖a.val.2‖
  apply max_le
  · exact ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (Matrix2.projection_norm_le X))).trans (le_max_left _ _)
  · exact ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (evenProjection_norm_le c))).trans (le_max_right _ _)

theorem cycleRight_norm (a : A) : ‖cycleRight c hc a‖ ≤ ‖a‖ := by
  change max ‖(a.val.1).val*(Matrix2.projection X)‖ ‖a.val.2*P‖ ≤ max ‖a.val.1‖ ‖a.val.2‖
  apply max_le
  · exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (Matrix2.projection_norm_le X))).trans (le_max_left _ _)
  · exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (evenProjection_norm_le c))).trans (le_max_right _ _)

def cycleLeftCLM : A →L[𝕜] A where
  toFun := cycleLeft c hc
  map_add' a b := Subtype.ext (Prod.ext (Subtype.ext (mul_add _ _ _)) (mul_add _ _ _))
  map_smul' r a := Subtype.ext (Prod.ext (Subtype.ext (mul_smul_comm _ _ _)) (mul_smul_comm _ _ _))
  cont := by
    have h₀ : Continuous fun a : A => a.val.1.val :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have h₁ : Continuous fun a : A => Matrix2.leftProjection X a.val.1 :=
      (continuous_const.mul h₀).subtype_mk _
    have h₂ : Continuous fun a : A => P * a.val.2 :=
      continuous_const.mul (continuous_snd.comp continuous_subtype_val)
    exact (h₁.prodMk h₂).subtype_mk _

def cycleRightCLM : A →L[𝕜] A where
  toFun := cycleRight c hc
  map_add' a b := Subtype.ext (Prod.ext (Subtype.ext (add_mul _ _ _)) (add_mul _ _ _))
  map_smul' r a := Subtype.ext (Prod.ext (Subtype.ext (smul_mul_assoc _ _ _)) (smul_mul_assoc _ _ _))
  cont := by
    have h₀ : Continuous fun a : A => a.val.1.val :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have h₁ : Continuous fun a : A => Matrix2.rightProjection X a.val.1 :=
      (h₀.mul continuous_const).subtype_mk _
    have h₂ : Continuous fun a : A => a.val.2 * P :=
      (continuous_snd.comp continuous_subtype_val).mul continuous_const
    exact (h₁.prodMk h₂).subtype_mk _

def graphLift (a : B) : A := ⟨(a,liftMatrix c a),rfl⟩

def compactGraph (T : compact c.E) : A := ⟨(0,T.val),by
  change q c T.val=q c (liftMatrix c 0)
  rw [map_zero,map_zero]
  exact quotient_compact_zero c _ T.property⟩

theorem graphLift_continuous : Continuous (graphLift c hc) :=
  (continuous_id.prodMk (liftMatrix c).continuous).subtype_mk _

theorem compactGraph_continuous : Continuous (compactGraph c hc) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

def matrixUnit (i j : Fin 2) (a : X.alg.carrier) : B :=
  Matrix2.ofEntries X fun m n => if m=i ∧ n=j then a else 0

theorem entry_matrixUnit (i j m n : Fin 2) (a : X.alg.carrier) :
    Matrix2.entry X (matrixUnit (X:=X) i j a) m n = if m=i ∧ n=j then a else 0 :=
  Matrix2.entry_ofEntries X _ _ _

theorem liftMatrix_matrixUnit (i j : Fin 2) (a : X.alg.carrier) :
    liftMatrix c (matrixUnit (X:=X) i j a) = liftedEntry c i j a := by
  rw [liftMatrix_apply,Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [entry_matrixUnit,and_self,ite_eq_left,eq_self]
    · intro n hn hn'
      rw [entry_matrixUnit,ite_eq_right (fun h => hn' h.2),map_zero]
    · simp
  · intro m hm hm'
    apply Finset.sum_eq_zero
    intro n hn
    rw [entry_matrixUnit,ite_eq_right (fun h => hm' h.1),map_zero]
  · simp

theorem liftedEntry_left_zero (j : Fin 2) (a : X.alg.carrier) :
    P*liftedEntry c 0 j a=liftedEntry c 0 j a := by
  rw [liftedEntry_apply]
  change P * (P * repHom c a * liftedSwitch c 0 j) = P * repHom c a * liftedSwitch c 0 j
  rw [← mul_assoc,← mul_assoc,evenProjection_sq]

theorem liftedEntry_right_zero (i : Fin 2) (a : X.alg.carrier) :
    liftedEntry c i 0 a*P=liftedEntry c i 0 a := by
  fin_cases i
  · rw [liftedEntry_apply]
    change (P * repHom c a * 1) * P = P * repHom c a * 1
    rw [mul_one,mul_assoc,← evenProjection_comm,← mul_assoc,evenProjection_sq]
  · have h : (1-P)*P=0 := by rw [sub_mul,one_mul,evenProjection_sq,sub_self]
    have h' : (1-P)*(1-P)=1-P := by rw [mul_sub,h,mul_one,sub_zero]
    have hcomm : repHom c a*(1-P)=(1-P)*repHom c a := by
      rw [mul_sub,sub_mul,mul_one,one_mul,evenProjection_comm]
    rw [liftedEntry_apply]
    change ((1-P) * repHom c a * c.operator) * P = (1-P) * repHom c a * c.operator
    calc
      _ = (1-P) * repHom c a * ((1-P) * c.operator) := by
        rw [mul_assoc,operator_evenProjection]
      _ = ((1-P) * (repHom c a * (1-P))) * c.operator := by
        noncomm_ring
      _ = _ := by rw [hcomm,← mul_assoc (1-P) (1-P),h']

theorem liftedProjection_idempotent (i : Fin 2) :
    liftedProjection c i*liftedProjection c i=liftedProjection c i := by
  fin_cases i
  · exact evenProjection_sq c
  · change (1-P)*(1-P)=1-P
    have h : (1-P)*P=0 := by rw [sub_mul,one_mul,evenProjection_sq,sub_self]
    rw [mul_sub,mul_one,h,sub_zero]

theorem liftedProjection_star (i : Fin 2) : star (liftedProjection c i)=liftedProjection c i := by
  fin_cases i
  · exact evenProjection_star c
  · change star (1-P)=1-P
    rw [star_sub,star_one,evenProjection_star]

theorem liftedEntry_diag (i : Fin 2) (a : X.alg.carrier) :
    liftedEntry c i i a=liftedProjection c i*repHom c a := by
  rw [liftedEntry_apply,liftedSwitch,ite_eq_left rfl,mul_one]

theorem diagRep_mul (i : Fin 2) (a b : X.alg.carrier) :
    liftedEntry c i i (a*b)=liftedEntry c i i a*liftedEntry c i i b := by
  let p := liftedProjection c i
  have h : p*repHom c a=repHom c a*p := by
    fin_cases i
    · exact evenProjection_comm c a
    · change (1-P)*repHom c a=repHom c a*(1-P)
      rw [sub_mul,mul_sub,one_mul,mul_one,evenProjection_comm]
  simp only [liftedEntry_diag,map_mul]
  change p*(repHom c a*repHom c b)=p*repHom c a*(p*repHom c b)
  rw [← mul_assoc (p*repHom c a),mul_assoc p (repHom c a) p,← h,← mul_assoc p p,liftedProjection_idempotent,mul_assoc]

theorem diagRep_star (i : Fin 2) (a : X.alg.carrier) :
    liftedEntry c i i (star a)=star (liftedEntry c i i a) := by
  rw [liftedEntry_diag,liftedEntry_diag,star_mul,liftedProjection_star,← map_star (repHom c) a]
  fin_cases i
  · exact evenProjection_comm c _
  · change (1-P)*repHom c (star a)=repHom c (star a)*(1-P)
    rw [sub_mul,mul_sub,one_mul,mul_one,evenProjection_comm]

end Bost.KK.Factorization
