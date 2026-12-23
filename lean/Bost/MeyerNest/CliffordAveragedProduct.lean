module

public import Bost.MeyerNest.CliffordUngradedProduct
public import Bost.KK.Graded.OperatorHomotopy
public import Mathlib.Tactic.Module

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.MeyerNest

open Analytic KK.Uniqueness

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κ : CoefficientGrading β}
  {x : GradedKasparovCycle (CoefficientGrading.trivial α) κ}
  {y : GradedKasparovCycle κ (CoefficientGrading.trivial γ)}
  (U : LeftGradingInvolution y)

local notation "N" => y.E.hilbert
local notation "J" => U.adjointable.val
local notation "F" => y.operator.val
local notation "ρ" => y.representation
local notation "K" => Analytic.HilbertModule.compactOperators N

theorem involution_square : J*J = 1 := ContinuousLinearMap.ext U.square

theorem involution_twist (b : B) : J*ρ b = ρ (κ.grade b)*J :=
  ContinuousLinearMap.ext (U.representation b)

theorem involution_twist' (b : B) : ρ b*J = J*ρ (κ.grade b) := by
  rw [involution_twist,κ.involutive]

def averagedOperator : (N).adjointable := (1/2:ℂ) • (y.operator + U.adjointable*y.operator*U.adjointable)

theorem conjugate_compact_commutator (b : B) :
    ((J*F*J)*ρ b-ρ (κ.grade b)*(J*F*J)) ∈ K := by
  have he : (J*F*J)*ρ b-ρ (κ.grade b)*(J*F*J) =
      J*((F*ρ (κ.grade b)-ρ b*F)*J) := by
    calc
      _ = J*F*(J*ρ b) - (ρ (κ.grade b)*J)*F*J := by noncomm_ring
      _ = J*F*(ρ (κ.grade b)*J) - (J*ρ b)*F*J := by rw [involution_twist U b]
      _ = _ := by noncomm_ring
  rw [he]
  apply (N).adjointable_mul_mem_compact U.adjointable
  apply (N).mul_adjointable_mem_compact U.adjointable
  have h := y.compact_commutator (κ.grade b)
  rwa [κ.involutive] at h

theorem conjugate_compact_square (b : B) : (((J*F*J)*(J*F*J)-1)*ρ b) ∈ K := by
  have he : ((J*F*J)*(J*F*J)-1)*ρ b = J*(((F*F-1)*ρ (κ.grade b))*J) := by
    calc
      _ = (J*F*(J*J)*F*J-J*J)*ρ b := by
        have h : (J*F*J)*(J*F*J) = J*F*(J*J)*F*J := by noncomm_ring
        rw [h,involution_square U]
      _ = J*(F*F-1)*(J*ρ b) := by
        have h : J*(F*F-1)*(J*ρ b) = (J*F*F*J-J*J)*ρ b := by noncomm_ring
        rw [h,involution_square U,mul_one]
      _ = _ := by rw [involution_twist U b]; noncomm_ring
  rw [he]
  exact (N).adjointable_mul_mem_compact U.adjointable
    ((N).mul_adjointable_mem_compact U.adjointable (y.compact_square (κ.grade b)))

variable (left : B → B) (hleft : ∀ b, y.representation (left b) = U.adjointable.val*y.representation b)
  (hgrade : ∀ b, κ.grade (left b) = left (κ.grade b))

include hleft hgrade in
theorem conjugate_sub_compact (b : B) : ((J*F*J-F)*ρ b) ∈ K := by
  have hc : ((F*J-J*F)*ρ b) ∈ K := by
    have h : (F*J-J*F)*ρ b =
        (F*ρ (left b)-ρ (κ.grade (left b))*F)-J*(F*ρ b-ρ (κ.grade b)*F) := by
      rw [hgrade,hleft,hleft]
      noncomm_ring
    rw [h]
    exact (K).sub_mem (y.compact_commutator (left b))
      ((N).adjointable_mul_mem_compact U.adjointable (y.compact_commutator b))
  rw [show (J*F*J-F)*ρ b = J*((F*J-J*F)*ρ b) by
    calc
      _ = (J*F*J-(J*J)*F)*ρ b := by rw [involution_square,one_mul]
      _ = _ := by noncomm_ring]
  exact (N).adjointable_mul_mem_compact U.adjointable hc

theorem averagedOperator_commutes : Commute U.adjointable (averagedOperator U) := by
  apply Subtype.ext
  have hJ := involution_square U
  change J*((1/2:ℂ) • (F+J*F*J)) = ((1/2:ℂ) • (F+J*F*J))*J
  rw [mul_smul_comm,smul_mul_assoc]
  congr 1
  calc
    _ = J*F+(J*J)*F*J := by noncomm_ring
    _ = F*J+J*F*(J*J) := by rw [hJ,one_mul,mul_one,add_comm]
    _ = _ := by noncomm_ring

theorem averagedOperator_odd (v : (N).V) :
    y.grading ((averagedOperator U).val v) = -(averagedOperator U).val (y.grading v) := by
  change y.grading ((1/2:ℂ) • (F v + U.map (F (U.map v)))) =
    -((1/2:ℂ) • (F (y.grading v) + U.map (F (U.map (y.grading v)))))
  simp only [map_smul,map_add,← U.grading,y.operator_odd,map_neg,← neg_add,smul_neg]

theorem averagedOperator_selfAdjoint (hF : star y.operator = y.operator) :
    star (averagedOperator U) = averagedOperator U := by
  rw [averagedOperator,star_smul,star_add,star_mul,star_mul,U.adjointable_star,hF]
  have hr : star (1/2:ℂ) = (1/2:ℂ) := by norm_num
  rw [hr,mul_assoc]

theorem averagedOperator_commutator (b : B) :
    ((averagedOperator U).val*ρ b-ρ (κ.grade b)*(averagedOperator U).val) ∈ K := by
  change (((1/2:ℂ) • (F+J*F*J))*ρ b-ρ (κ.grade b)*((1/2:ℂ) • (F+J*F*J))) ∈ K
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,add_mul,mul_add]
  rw [show F*ρ b+(J*F*J)*ρ b-(ρ (κ.grade b)*F+ρ (κ.grade b)*(J*F*J)) =
    (F*ρ b-ρ (κ.grade b)*F)+((J*F*J)*ρ b-ρ (κ.grade b)*(J*F*J)) by abel]
  exact (K).smul_mem _ ((K).add_mem (y.compact_commutator b) (conjugate_compact_commutator U b))

include hleft hgrade in
theorem averagedOperator_square (b : B) :
    (((averagedOperator U).val*(averagedOperator U).val-1)*ρ b) ∈ K := by
  let F' : (N).adjointable := U.adjointable*y.operator*U.adjointable
  let D := F'-y.operator
  have hd : D.val*ρ b ∈ K := conjugate_sub_compact U left hleft hgrade b
  have hs : ((F'.val*F'.val-1)*ρ b) ∈ K := conjugate_compact_square U b
  have he : ((averagedOperator U).val*(averagedOperator U).val-1)*ρ b =
      (1/2:ℂ) • (((F*F-1)*ρ b)+((F'.val*F'.val-1)*ρ b)) -
        (1/4:ℂ) • (D.val*(D.val*ρ b)) := by
    change (((1/2:ℂ) • (F+F'.val))*((1/2:ℂ) • (F+F'.val))-1)*ρ b = _
    rw [smul_mul_smul_comm,show (1/2:ℂ)*(1/2) = 1/4 by norm_num]
    simp only [D,Subalgebra.coe_sub,sub_mul,mul_sub,smul_mul_assoc,add_mul,mul_add,one_mul,smul_add,smul_sub,
      mul_assoc]
    module
  rw [he]
  exact (K).sub_mem ((K).smul_mem _ ((K).add_mem (y.compact_square b) hs))
    ((K).smul_mem _ ((N).adjointable_mul_mem_compact D hd))

variable (hF : star y.operator = y.operator)
  (hFG : ∀ g, y.E.translateMap g y.operator.val = y.operator.val)

theorem translate_involution (g : G) : y.E.translateMap g J = J := by
  ext v
  rw [y.E.translateMap_apply]
  change y.E.act g (U.map (y.E.act g⁻¹ v)) = U.map v
  rw [U.equivariant,← y.E.act_mul,mul_inv_cancel,y.E.act_one]

include hFG in
theorem translate_averagedOperator (g : G) :
    y.E.translateMap g (averagedOperator U).val = (averagedOperator U).val := by
  change y.E.translateMap g ((1/2:ℂ) • (F+J*F*J)) = _
  rw [map_smul,map_add,y.E.translateMap_mul,y.E.translateMap_mul,translate_involution,hFG]
  rfl

def averagedCycle : GradedKasparovCycle κ (CoefficientGrading.trivial γ) :=
  y.gradedWithOperator (averagedOperator U)
    ⟨averagedOperator_odd U,averagedOperator_commutator U,averagedOperator_square U left hleft hgrade,
      fun b => by rw [averagedOperator_selfAdjoint U hF,sub_self,zero_mul]; exact (K).zero_mem,
      fun g b => by rw [translate_averagedOperator U hFG,sub_self,zero_mul]; exact (K).zero_mem⟩
    (fun b => by simpa only [translate_averagedOperator U hFG,sub_self,zero_mul] using
      (continuous_const : Continuous fun _ : G => (0 : (N).V →L[ℂ] (N).V)))

local notation "y'" => averagedCycle U left hleft hgrade hF hFG

def averagedGradingMultiplier : LeftGradingMultiplier y' where
  toLeftGradingInvolution := ⟨U.map,U.square,U.inner,U.equivariant,U.grading,U.representation⟩
  operator v := DFunLike.congr_fun (congrArg Subtype.val (averagedOperator_commutes U).eq) v

theorem averagedProductWith (R : RightGradingMultiplier x)
    (z : ContinuousKasparovCycle α γ)
    (T : x.E.hilbert.V →L[ℂ] ((N).V →L[ℂ] z.E.hilbert.V))
    (hT : ∀ e f, T (R.map e) f = T e (U.map f))
    (h : GradedProductWith κ x y z T) :
    GradedProductWith κ x (averagedCycle U left hleft hgrade hF hFG) z T := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  refine ⟨h₁,h₂,h₃,h₄,h₅,?_,h₇⟩
  intro e
  have hm (v : x.E.hilbert.V) : (T v).comp J = T (R.map v) :=
    ContinuousLinearMap.ext fun w => (hT v w).symm
  have hc : (T e).comp (J*F*J)-z.operator.val.comp (T (x.grading e)) ∈
      (N).mixedCompactOperators z.E.hilbert := by
    have he : (T e).comp (J*F*J)-z.operator.val.comp (T (x.grading e)) =
        ((T (R.map e)).comp F-z.operator.val.comp (T (x.grading (R.map e)))).comp J := by
      rw [sub_comp,comp_assoc (z.operator.val),hm,← R.grading,R.square]
      rw [mul_def,mul_def,← comp_assoc,← comp_assoc,hm]
    rw [he]
    exact (N).adjointable_precomp_mixedCompact z.E.hilbert U.adjointable (h₆ (R.map e))
  change (T e).comp ((1/2:ℂ) • (F+J*F*J))-z.operator.val.comp (T (x.grading e)) ∈
    (N).mixedCompactOperators z.E.hilbert
  rw [comp_smul,comp_add]
  have he : (1/2:ℂ) • ((T e).comp F+(T e).comp (J*F*J))-z.operator.val.comp (T (x.grading e)) =
      (1/2:ℂ) • (((T e).comp F-z.operator.val.comp (T (x.grading e)))+
        ((T e).comp (J*F*J)-z.operator.val.comp (T (x.grading e)))) := by
    module
  rw [he]
  exact ((N).mixedCompactOperators _).smul_mem _ (((N).mixedCompactOperators _).add_mem (h₆ e) hc)

end Bost.MeyerNest
