module

public import Bost.Amenable.HigsonKasparovOddSuspensionWeights
public import Bost.KK.Group.Diagonal
public import Bost.KK.SuspensionCycle

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.Group Bost.KK.Suspension Bost.Statement ContinuousLinearMap
open Set Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.OddSuspension

variable {B : Type*} [NonUnitalCStarAlgebra B] [Fact (IsCStar ℂ B)]
  (M : HilbertModule ℂ B)

local notation "D" => sumModule M M

def pairGrade : (D).adjointable := diagAdj M M (1,-1)

def pairReal (F : M.adjointable) : (D).adjointable := diagAdj M M (F,F)*swapAdj M

def pairImag : (D).adjointable := Complex.I • (pairGrade M*swapAdj M)

theorem pairGrade_star : star (pairGrade M)=pairGrade M := by
  rw [pairGrade,← map_star]
  apply congrArg (diagAdj M M)
  apply Prod.ext
  · change star (1 : M.adjointable)=1
    exact star_one _
  · change star (-1 : M.adjointable)=-1
    rw [star_neg,star_one]

theorem pairGrade_square : pairGrade M*pairGrade M=1 := by
  rw [pairGrade,← map_mul,← map_one (diagAdj M M)]
  apply congrArg (diagAdj M M)
  apply Prod.ext
  · change (1 : M.adjointable)*1=1
    exact one_mul _
  · change (-1 : M.adjointable)*(-1)=1
    rw [neg_mul_neg,one_mul]

theorem pairReal_apply (F : M.adjointable) (z : (D).V) :
    (pairReal M F).val z=sumMk M M (F.val z.2) (F.val z.1) := rfl

theorem pairImag_apply (z : (D).V) :
    (pairImag M).val z=sumMk M M (Complex.I • z.2) (Complex.I • (-z.1)) := rfl

theorem pairGrade_apply (z : (D).V) :
    (pairGrade M).val z=sumMk M M z.1 (-z.2) := rfl

theorem pairReal_star (F : M.adjointable) (hF : star F=F) :
    star (pairReal M F)=pairReal M F := by
  apply Subtype.ext
  exact ((D).isAdjoint_star (pairReal M F)).unique (by
    intro z w
    change M.inner (F.val z.2) w.1+M.inner (F.val z.1) w.2 =
      M.inner z.1 (F.val w.2)+M.inner z.2 (F.val w.1)
    have h := M.isAdjoint_star F
    rw [hF] at h
    rw [h,h,add_comm])

theorem pairImag_star : star (pairImag M)=pairImag M := by
  apply Subtype.ext
  exact ((D).isAdjoint_star (pairImag M)).unique (by
    intro z w
    change M.inner (Complex.I • z.2) w.1+M.inner (Complex.I • (-z.1)) w.2 =
      M.inner z.1 (Complex.I • w.2)+M.inner z.2 (Complex.I • (-w.1))
    have hl (x y : M.V) : M.inner (-x) y = -(M.inner x y) := by
      rw [← neg_one_smul ℂ x,M.inner_smul_left,star_neg,star_one,neg_one_smul]
    have hr (x y : M.V) : M.inner x (-y) = -(M.inner x y) := by
      rw [← neg_one_smul ℂ y,M.inner_smul,neg_one_smul]
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    simp only [M.inner_smul_left,M.inner_smul,hl,hr,hI,neg_smul,smul_neg,neg_neg]
    exact add_comm _ _)

theorem pairReal_square (F : M.adjointable) :
    pairReal M F*pairReal M F=diagAdj M M (F*F,F*F) := by
  apply Subtype.ext
  exact ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl

theorem pairImag_square : pairImag M*pairImag M=1 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · change Complex.I • (Complex.I • (-z.1))=z.1
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]
  · change Complex.I • (-(Complex.I • z.2))=z.2
    rw [smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]

theorem pairReal_odd (F : M.adjointable) :
    pairGrade M*pairReal M F=-(pairReal M F*pairGrade M) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · change F.val z.2=-(F.val (-z.2))
    rw [map_neg,neg_neg]
  · rfl

theorem pairImag_odd :
    pairGrade M*pairImag M=-(pairImag M*pairGrade M) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · change Complex.I • z.2=-(Complex.I • (-z.2))
    rw [smul_neg,neg_neg]
  · rfl

theorem pairRealImag_anticommute (F : M.adjointable) :
    pairReal M F*pairImag M+pairImag M*pairReal M F=0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · change F.val (Complex.I • (-z.1))+Complex.I • F.val z.1=0
    rw [map_smul,map_neg,smul_neg,neg_add_cancel]
  · change F.val (Complex.I • z.2)+Complex.I • (-(F.val z.2))=0
    rw [map_smul,smul_neg,add_neg_cancel]

theorem pairReal_square_compact (F : M.adjointable) (hF : F.val*F.val-1 ∈ M.compactOperators) :
    ((pairReal M F).val*(pairReal M F).val-1) ∈ (D).compactOperators := by
  have h : (pairReal M F).val*(pairReal M F).val-1 =
      diagOp M M (F.val*F.val-1) (F.val*F.val-1) :=
    ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl
  rw [h]
  exact diagOp_mem_compact M M hF hF

def suspendedOperatorAt (F : M.adjointable) (t : openCube 1) : (D).adjointable :=
  cosineWeight t • pairReal M F+sineWeight t • pairImag M

theorem suspendedOperatorAt_star (F : M.adjointable) (hF : star F=F) (t : openCube 1) :
    star (suspendedOperatorAt M F t)=suspendedOperatorAt M F t := by
  rw [suspendedOperatorAt,star_add,star_smul,star_smul,cosineWeight_real,sineWeight_real,
    pairReal_star M F hF,pairImag_star]

theorem suspendedOperatorAt_odd (F : M.adjointable) (t : openCube 1) :
    pairGrade M*suspendedOperatorAt M F t=-(suspendedOperatorAt M F t*pairGrade M) := by
  rw [suspendedOperatorAt,mul_add,add_mul,mul_smul_comm,mul_smul_comm,pairReal_odd,pairImag_odd,
    smul_mul_assoc,smul_mul_assoc,smul_neg,smul_neg,neg_add]

theorem suspendedOperatorAt_square (F : M.adjointable) (t : openCube 1) :
    suspendedOperatorAt M F t*suspendedOperatorAt M F t-1 =
      (cosineWeight t)^2 • (pairReal M F*pairReal M F-1) := by
  let c := cosineWeight t
  let s := sineWeight t
  let X := pairReal M F
  let Y := pairImag M
  have hXY : X*Y+Y*X=0 := pairRealImag_anticommute M F
  have hY : Y*Y=1 := pairImag_square M
  have hc : c^2+s^2=1 := weightIdentity t
  have hXX : (c • X)*(c • X)=c^2 • (X*X) := by rw [smul_mul_smul_comm,pow_two]
  have hYY : (s • Y)*(s • Y)=s^2 • (Y*Y) := by rw [smul_mul_smul_comm,pow_two]
  have hXY' : (c • X)*(s • Y)=(c*s) • (X*Y) := smul_mul_smul_comm _ _ _ _
  have hYX : (s • Y)*(c • X)=(c*s) • (Y*X) := by rw [smul_mul_smul_comm,mul_comm s c]
  change (c • X+s • Y)*(c • X+s • Y)-1 = c^2 • (X*X-1)
  calc
    _ = (c^2) • (X*X)+(c*s) • (X*Y+Y*X)+(s^2) • (Y*Y)-1 := by
      rw [add_mul,mul_add,mul_add,hXX,hYY,hXY',hYX,smul_add]
      abel
    _ = c^2 • (X*X-1) := by
      rw [hXY,hY,smul_zero,add_zero,smul_sub]
      have he : (c^2:ℂ) • (1:(D).adjointable)+(s^2:ℂ) • (1:(D).adjointable)=1 := by
        rw [← add_smul,hc,one_smul]
      calc
        _ = c^2 • (X*X)+s^2 • (1:(D).adjointable)-
            (c^2 • (1:(D).adjointable)+s^2 • (1:(D).adjointable)) := by rw [he]
        _ = _ := by abel

end Bost.Amenable.HigsonKasparov.OddSuspension
