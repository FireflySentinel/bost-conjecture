module

public import Bost.Amenable.HigsonKasparovRealCoordinates
public import Bost.Amenable.HigsonKasparovStageCenter

@[expose] public noncomputable section

open Filter Topology
open scoped ZeroAtInfty CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {m : ℕ}

def stageAffineHomeo (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) : StageSpace m ≃ₜ StageSpace m where
  toFun x := (x.1,u x.2.1,u x.2.2+b)
  invFun x := (x.1,u.symm x.2.1,u.symm (x.2.2-b))
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_fst.prodMk
    ((u.continuous.comp continuous_snd.fst).prodMk ((u.continuous.comp continuous_snd.snd).add continuous_const))
  continuous_invFun := continuous_fst.prodMk
    ((u.symm.continuous.comp continuous_snd.fst).prodMk
      (u.symm.continuous.comp (continuous_snd.snd.sub continuous_const)))

def stageFiberAction (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) : SpinOps m ≃⋆ₐ[ℂ] SpinOps m :=
  (fockAction (complexifyCoordinates u)).conjStarAlgEquiv

theorem stageFiberAction_one (m : ℕ) : stageFiberAction (1 : RealVec m ≃ₗᵢ[ℝ] RealVec m) = 1 := by
  rw [stageFiberAction,complexifyCoordinates_one,fockAction_one]
  rfl

theorem stageFiberAction_mul_apply (u v : RealVec m ≃ₗᵢ[ℝ] RealVec m) (T : SpinOps m) :
    stageFiberAction (u*v) T = stageFiberAction u (stageFiberAction v T) := by
  let a := fockAction (complexifyCoordinates u)
  let b := fockAction (complexifyCoordinates v)
  have h : fockAction (complexifyCoordinates (u*v)) = b.trans a := by
    rw [complexifyCoordinates_mul,fockAction_mul]
    rfl
  change (fockAction (complexifyCoordinates (u*v))).conjStarAlgEquiv T = a.conjStarAlgEquiv (b.conjStarAlgEquiv T)
  rw [h,LinearIsometryEquiv.conjStarAlgEquiv_trans]
  rfl

def stageAffineFunction (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) (f : Stage m) : Stage m where
  toFun x := stageFiberAction u (f ((stageAffineHomeo u b).symm x))
  continuous_toFun := (map_continuous (stageFiberAction u)).comp
    ((map_continuous f).comp (stageAffineHomeo u b).symm.continuous)
  zero_at_infty' := by
    have h := (ZeroAtInftyContinuousMapClass.zero_at_infty f).comp
      ((isProperMap_iff_tendsto_cocompact.mp (stageAffineHomeo u b).symm.isProperMap).2)
    have hf := (map_continuous (stageFiberAction u)).tendsto (0 : SpinOps m)
    rw [map_zero] at hf
    exact hf.comp h

def stageAffineHom (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) :=
  fieldHom (stageAffineFunction u b) (fun _ => (stageFiberAction u).toStarAlgHom.comp (StarAlgHom.fst ℂ _ _))
    (stageAffineHomeo u b).symm (stageAffineHomeo u b).symm (fun _ _ => rfl)

theorem stageAffineFunction_one (f : Stage m) : stageAffineFunction 1 0 f = f := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change stageFiberAction (1 : RealVec m ≃ₗᵢ[ℝ] RealVec m) (f ((stageAffineHomeo 1 0).symm x)) = _
  rw [stageFiberAction_one]
  change f (x.1,(1 : RealVec m ≃ₗᵢ[ℝ] RealVec m).symm x.2.1,
    (1 : RealVec m ≃ₗᵢ[ℝ] RealVec m).symm (x.2.2-0)) = f x
  rw [show (1 : RealVec m ≃ₗᵢ[ℝ] RealVec m).symm = 1 from rfl,sub_zero]
  rfl

theorem stageAffineHomeo_symm_comp (u v : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b c : RealVec m) (x : StageSpace m) :
    (stageAffineHomeo v c).symm ((stageAffineHomeo u b).symm x) =
      (stageAffineHomeo (u*v) (u c+b)).symm x := by
  change (x.1,v.symm (u.symm x.2.1),v.symm (u.symm (x.2.2-b)-c)) =
    (x.1,(u*v).symm x.2.1,(u*v).symm (x.2.2-(u c+b)))
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · change v.symm (u.symm (x.2.2-b)-c) = v.symm (u.symm (x.2.2-(u c+b)))
      congr 1
      rw [show x.2.2-(u c+b) = (x.2.2-b)-u c by abel,
        map_sub u.symm (x.2.2-b) (u c),u.symm_apply_apply]

theorem stageAffineFunction_mul (u v : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b c : RealVec m) (f : Stage m) :
    stageAffineFunction u b (stageAffineFunction v c f) = stageAffineFunction (u*v) (u c+b) f := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change stageFiberAction u (stageFiberAction v (f ((stageAffineHomeo v c).symm ((stageAffineHomeo u b).symm x)))) =
    stageFiberAction (u*v) (f ((stageAffineHomeo (u*v) (u c+b)).symm x))
  rw [stageAffineHomeo_symm_comp,stageFiberAction_mul_apply]

theorem stageCenterPoint_act {G : Type*} [Group G] (A : AffineData (RealVec m) G) (g : G) (x : StageSpace m) :
    stageCenterPoint (stageAffineHomeo (A.linear g) (A.cocycle g) x) = centerAction (RealVec m) A g (stageCenterPoint x) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · change weakVector (RealVec m) (A.linear g x.2.1) = rotate (RealVec m) A g (weakVector (RealVec m) x.2.1)
      rw [rotate,strongVector_weakVector]
    · change weakVector (RealVec m) (A.linear g x.2.2+A.cocycle g) =
        move (RealVec m) A g (weakVector (RealVec m) x.2.2)
      rw [move,strongVector_weakVector]
  · change (bottRadius (x.1,A.linear g x.2.1,A.linear g x.2.2+A.cocycle g))^2 =
      (bottRadius x)^2 - vectorRadius (RealVec m) (weakVector (RealVec m) x.2.2) +
        vectorRadius (RealVec m) (move (RealVec m) A g (weakVector (RealVec m) x.2.2))
    rw [bottRadius_sq,bottRadius_sq,vectorRadius_weakVector,move,strongVector_weakVector,vectorRadius_weakVector]
    simp only [(A.linear g).norm_map,add_sub_cancel_right]

end Bost.Amenable.HigsonKasparov
