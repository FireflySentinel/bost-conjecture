module

public import Bost.Amenable.HigsonKasparovBlockNaturality
public import Bost.Amenable.HigsonKasparovTripleOperators

@[expose] public noncomputable section

open Filter Topology
open scoped ZeroAtInfty TensorProduct CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {m n : ℕ}

def gradeCoordinates (m : ℕ) : StageSpace m ≃ₜ StageSpace m where
  toFun x := (-x.1,x.2)
  invFun x := (-x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_fst.neg.prodMk continuous_snd
  continuous_invFun := continuous_fst.neg.prodMk continuous_snd

def gradeNeg (m : ℕ) : RealVec m ≃ₗᵢ[ℝ] RealVec m := LinearIsometryEquiv.neg ℝ

theorem gradeNeg_apply (x : RealVec m) : gradeNeg m x = -x := rfl

theorem gradeNeg_mul_self (m : ℕ) : gradeNeg m * gradeNeg m = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  change -(-x) = x
  rw [neg_neg]

theorem gradeNeg_commute (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) :
    gradeNeg m * u = u * gradeNeg m := by
  apply LinearIsometryEquiv.ext
  intro x
  change -(u x) = u (-x)
  rw [map_neg]

theorem gradeNeg_block (m n : ℕ) :
    realBlock (gradeNeg m) (gradeNeg n) = gradeNeg (m+n) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (realSplitLinearEquiv m n).injective
  change realSplit (realBlock (gradeNeg m) (gradeNeg n) x) = realSplit (gradeNeg (m+n) x)
  rw [realSplit_realBlock,gradeNeg_apply]
  exact ((realSplitLinearEquiv m n).map_neg x).symm

def stageGradingFunction (f : Stage m) : Stage m where
  toFun x := stageFiberAction (gradeNeg m) (f (gradeCoordinates m x))
  continuous_toFun := (map_continuous (stageFiberAction (gradeNeg m))).comp
    ((map_continuous f).comp (gradeCoordinates m).continuous)
  zero_at_infty' := by
    have h := (ZeroAtInftyContinuousMapClass.zero_at_infty f).comp
      ((isProperMap_iff_tendsto_cocompact.mp (gradeCoordinates m).isProperMap).2)
    have hf := (map_continuous (stageFiberAction (gradeNeg m))).tendsto (0 : SpinOps m)
    rw [map_zero] at hf
    exact hf.comp h

def stageGrading (m : ℕ) : Stage m →⋆ₙₐ[ℂ] Stage m :=
  fieldHom (stageGradingFunction (m:=m)) (fun _ => (stageFiberAction (gradeNeg m)).toStarAlgHom.comp (StarAlgHom.fst ℂ _ _))
    (gradeCoordinates m) (gradeCoordinates m) (fun _ _ => rfl)

theorem stageGrading_apply (f : Stage m) (x : StageSpace m) :
    stageGrading m f x = stageFiberAction (gradeNeg m) (f (gradeCoordinates m x)) := rfl

theorem stageGrading_involutive (f : Stage m) : stageGrading m (stageGrading m f) = f := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [stageGrading_apply,stageGrading_apply,← stageFiberAction_mul_apply,gradeNeg_mul_self,stageFiberAction_one]
  change f (-(-x.1),x.2) = f x
  rw [neg_neg]

theorem gradeCoordinates_radius (x : StageSpace m) : bottRadius (gradeCoordinates m x) = bottRadius x := by
  change Real.sqrt ((-x.1)^2+‖x.2.1‖^2+‖x.2.2‖^2) = _
  rw [neg_sq]
  rfl

theorem gradeCoordinates_bottOp (x : StageSpace m) :
    stageFiberAction (gradeNeg m) (bottOp (gradeCoordinates m x)) = -bottOp x := by
  have h := bottOp_coordinates_covariance (gradeNeg m) (gradeCoordinates m x)
  change stageFiberAction (gradeNeg m) (bottOp (gradeCoordinates m x)) = _ at h
  rw [h]
  change bottOp (-x.1,-x.2.1,-x.2.2) = _
  have hz : complexPosition (-x.2.1) (-x.2.2) = -complexPosition x.2.1 x.2.2 := by
    ext i
    change Complex.mk (-(x.2.2 i)) (-(x.2.1 i)) = -Complex.mk (x.2.2 i) (x.2.1 i)
    apply Complex.ext <;> rfl
  rw [bottOp,bottOp,hz]
  have hc : clOp (-complexPosition x.2.1 x.2.2) = -clOp (complexPosition x.2.1 x.2.2) :=
    map_neg (clOpRealLinear m) _
  rw [hc,Complex.ofReal_neg]
  apply ContinuousLinearMap.ext
  intro v
  change (-((x.1:ℂ)) • spinParity m v)+(-clOp (complexPosition x.2.1 x.2.2) v) =
    -((x.1:ℂ) • spinParity m v+clOp (complexPosition x.2.1 x.2.2) v)
  rw [neg_smul,neg_add]

theorem stageGrading_affine (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) (f : Stage m) :
    stageGrading m (stageAffineFunction u b f) = stageAffineFunction u b (stageGrading m f) := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change stageFiberAction (gradeNeg m) (stageFiberAction u (f ((stageAffineHomeo u b).symm (gradeCoordinates m x)))) =
    stageFiberAction u (stageFiberAction (gradeNeg m) (f (gradeCoordinates m ((stageAffineHomeo u b).symm x))))
  have h : (stageAffineHomeo u b).symm (gradeCoordinates m x) = gradeCoordinates m ((stageAffineHomeo u b).symm x) := rfl
  rw [h,← stageFiberAction_mul_apply,gradeNeg_commute,stageFiberAction_mul_apply]

theorem positiveSpectralPart_neg {B : Type*} [CStarAlgebra B] (r : ℝ) (T : B) :
    positiveSpectralPart r (-T) = 1-positiveSpectralPart r T := by
  simp only [positiveSpectralPart,smul_neg,smul_add]
  have h : (1/2:ℝ) • (1:B)+(1/2:ℝ) • (1:B)=1 := by
    rw [← add_smul,show (1/2:ℝ)+(1/2:ℝ)=1 by norm_num,one_smul]
  apply eq_sub_of_add_eq
  calc
    _ = (1/2:ℝ) • (1:B)+(1/2:ℝ) • (1:B) := by abel
    _ = _ := h

theorem spectralBlend_neg {B : Type*} [CStarAlgebra B] (r : ℝ) (T X Y : B) :
    spectralBlend r (-T) X Y = spectralBlend r T Y X := by
  rw [spectralBlend,spectralBlend,positiveSpectralPart_neg,sub_sub_cancel,add_comm]

theorem stageGrading_transition (f : Stage m) :
    stageGrading (m+n) (stageTransition m n f) = stageTransition m n (stageGrading m f) := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  let y := splitStageCoordinates m n x
  let z := splitStageCoordinates m n (gradeCoordinates (m+n) x)
  let U := fockAction (complexifyCoordinates (gradeNeg m))
  let V := fockAction (complexifyCoordinates (gradeNeg n))
  let q := TensorProduct.congrIsometry U V
  have hz₁ : z.1 = gradeCoordinates n y.1 := rfl
  have hz₂ : z.2 = y.2 := rfl
  have hr : bottRadius z.1 = bottRadius y.1 := by rw [hz₁,gradeCoordinates_radius]
  have hp : splitPositive z = splitPositive y := by
    change (bottRadius z.1,z.2) = (bottRadius y.1,y.2)
    rw [hr,hz₂]
  have hn : splitNegative z = splitNegative y := by
    change (-bottRadius z.1,z.2) = (-bottRadius y.1,y.2)
    rw [hr,hz₂]
  change stageFiberAction (gradeNeg (m+n)) (splitSpinHom m n (transitionFunction f z)) =
    splitSpinHom m n (transitionFunction (stageGrading m f) y)
  rw [← gradeNeg_block,splitSpinHom_conj_block,transition_as_blend,transition_as_blend]
  apply congrArg (splitSpinHom m n)
  change q.conjStarAlgEquiv.toStarAlgHom (spectralBlend (bottRadius z.1) (secondTensor _ _ (bottOp z.1))
    (firstTensor _ _ (f (splitPositive z))) (firstTensor _ _ (f (splitNegative z)))) =
    spectralBlend (bottRadius y.1) (secondTensor _ _ (bottOp y.1))
      (firstTensor _ _ (stageGrading m f (splitPositive y))) (firstTensor _ _ (stageGrading m f (splitNegative y)))
  rw [starAlgHom_spectralBlend]
  change (spectralBlend (bottRadius z.1) (q.conjStarAlgEquiv (secondTensor _ _ (bottOp z.1)))
    (q.conjStarAlgEquiv (firstTensor _ _ (f (splitPositive z)))) (q.conjStarAlgEquiv (firstTensor _ _ (f (splitNegative z))))) = _
  dsimp only [q]
  rw [tensorConj_second,tensorConj_first,tensorConj_first,hr,hp,hn,hz₁]
  change spectralBlend _ (secondTensor _ _ (stageFiberAction (gradeNeg n) (bottOp (gradeCoordinates n y.1))))
    (firstTensor _ _ (stageFiberAction (gradeNeg m) (f (splitPositive y))))
    (firstTensor _ _ (stageFiberAction (gradeNeg m) (f (splitNegative y)))) = _
  rw [gradeCoordinates_bottOp,map_neg,spectralBlend_neg,stageGrading_apply,stageGrading_apply]
  have h₁ : gradeCoordinates m (splitPositive y) = splitNegative y := rfl
  have h₂ : gradeCoordinates m (splitNegative y) = splitPositive y := by
    change (-(-bottRadius y.1),y.2) = _
    rw [neg_neg]
    rfl
  rw [h₁,h₂]

end Bost.Amenable.HigsonKasparov
