module

public import Bost.Amenable.HigsonKasparovBlockFock
public import Bost.Amenable.HigsonKasparovStageAction
public import Bost.Amenable.HigsonKasparovComposition

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.Amenable.HigsonKasparov

variable {m n : ℕ}

theorem splitSpinHom_conj_block (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n)
    (T : SplitSpinOps m n) :
    stageFiberAction (realBlock u v) (splitSpinHom m n T) =
      splitSpinHom m n ((TensorProduct.congrIsometry (fockAction (complexifyCoordinates u))
        (fockAction (complexifyCoordinates v))).conjStarAlgEquiv T) := by
  have h := congrArg (fun e : (Fock m ⊗[ℂ] Fock n) ≃ₗᵢ[ℂ] Fock (m+n) => e.conjStarAlgEquiv T)
    (fockAction_realBlock u v)
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_trans] at h
  exact h

theorem tensorConj_first {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    [CompleteSpace (E ⊗[ℂ] F)] (u : E ≃ₗᵢ[ℂ] E) (v : F ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) :
    (TensorProduct.congrIsometry u v).conjStarAlgEquiv (firstTensor E F T) =
      firstTensor E F (u.conjStarAlgEquiv T) := by
  apply ContinuousLinearMap.coe_injective
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change (TensorProduct.congrIsometry u v).conjStarAlgEquiv (firstTensor E F T) (x ⊗ₜ[ℂ] y) = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,TensorProduct.congrIsometry_symm]
  change TensorProduct.congrIsometry u v (firstTensor E F T ((u.symm x) ⊗ₜ[ℂ] (v.symm y))) = _
  rw [firstTensor_apply]
  change u (T (u.symm x)) ⊗ₜ[ℂ] v (v.symm y) = firstTensor E F (u.conjStarAlgEquiv T) (x ⊗ₜ[ℂ] y)
  rw [v.apply_symm_apply,firstTensor_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

theorem tensorConj_second {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    [CompleteSpace (E ⊗[ℂ] F)] (u : E ≃ₗᵢ[ℂ] E) (v : F ≃ₗᵢ[ℂ] F) (T : F →L[ℂ] F) :
    (TensorProduct.congrIsometry u v).conjStarAlgEquiv (secondTensor E F T) =
      secondTensor E F (v.conjStarAlgEquiv T) := by
  apply ContinuousLinearMap.coe_injective
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change (TensorProduct.congrIsometry u v).conjStarAlgEquiv (secondTensor E F T) (x ⊗ₜ[ℂ] y) = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,TensorProduct.congrIsometry_symm]
  change TensorProduct.congrIsometry u v (secondTensor E F T ((u.symm x) ⊗ₜ[ℂ] (v.symm y))) = _
  rw [secondTensor_apply]
  change u (u.symm x) ⊗ₜ[ℂ] v (T (v.symm y)) = secondTensor E F (v.conjStarAlgEquiv T) (x ⊗ₜ[ℂ] y)
  rw [u.apply_symm_apply,secondTensor_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

theorem starAlgHom_positiveSpectralPart {E F : Type*} [CStarAlgebra E] [CStarAlgebra F]
    (f : E →⋆ₐ[ℂ] F) (r : ℝ) (T : E) :
    f (positiveSpectralPart r T) = positiveSpectralPart r (f T) := by
  rw [positiveSpectralPart,positiveSpectralPart,RCLike.real_smul_eq_coe_smul (K:=ℂ),
    RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,map_add,map_one,
    RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul]

theorem starAlgHom_spectralBlend {E F : Type*} [CStarAlgebra E] [CStarAlgebra F]
    (f : E →⋆ₐ[ℂ] F) (r : ℝ) (T X Y : E) :
    f (spectralBlend r T X Y) = spectralBlend r (f T) (f X) (f Y) := by
  rw [spectralBlend,spectralBlend,map_add,map_mul,map_mul,map_sub,map_one,starAlgHom_positiveSpectralPart]

theorem transition_as_blend (f : Stage m) (x : SplitStageSpace m n) :
    transitionFunction f x =
      spectralBlend (bottRadius x.1) (splitBottOp x)
        (firstTensor (Fock m) (Fock n) (f (splitPositive x)))
        (firstTensor (Fock m) (Fock n) (f (splitNegative x))) := by
  rw [transitionFunction_apply]
  apply spectralPair_eq_blend
  intro hr
  rw [splitPositive,splitNegative,hr,neg_zero]

def splitBlockCoordinates (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n)
    (a : RealVec m) (x : SplitStageSpace m n) : SplitStageSpace m n :=
  (stageAffineHomeo v 0 x.1,u x.2.1,u x.2.2+a)

theorem splitStageCoordinates_block (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n)
    (a : RealVec m) (x : StageSpace (m+n)) :
    splitStageCoordinates m n (stageAffineHomeo (realBlock u v) (leftCoordinateIncl m n a) x) =
      splitBlockCoordinates u v a (splitStageCoordinates m n x) := by
  have hsplit (p q : RealVec (m+n)) : realSplit (m:=m) (n:=n) (p+q) =
      (realSplit p + realSplit q) := (realSplitLinearEquiv m n).map_add p q
  change ((x.1,((realSplit (realBlock u v x.2.1)).2,
      (realSplit (realBlock u v x.2.2+leftCoordinateIncl m n a)).2)),
      ((realSplit (realBlock u v x.2.1)).1,(realSplit (realBlock u v x.2.2+leftCoordinateIncl m n a)).1)) = _
  rw [hsplit,realSplit_realBlock,realSplit_realBlock,show realSplit (leftCoordinateIncl m n a) = (a,0)
    from realSplit_realJoin _]
  rfl

theorem bottRadius_block (u : RealVec n ≃ₗᵢ[ℝ] RealVec n) (x : StageSpace n) :
    bottRadius (stageAffineHomeo u 0 x) = bottRadius x := by
  change Real.sqrt (x.1^2+‖u x.2.1‖^2+‖u x.2.2+0‖^2) = _
  rw [add_zero,u.norm_map,u.norm_map]
  rfl

theorem splitPositive_block (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n)
    (a : RealVec m) (x : SplitStageSpace m n) :
    splitPositive (splitBlockCoordinates u v a x) = stageAffineHomeo u a (splitPositive x) := by
  change (bottRadius (stageAffineHomeo v 0 x.1),u x.2.1,u x.2.2+a) = _
  rw [bottRadius_block]
  rfl

theorem splitNegative_block (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n)
    (a : RealVec m) (x : SplitStageSpace m n) :
    splitNegative (splitBlockCoordinates u v a x) = stageAffineHomeo u a (splitNegative x) := by
  change (-bottRadius (stageAffineHomeo v 0 x.1),u x.2.1,u x.2.2+a) = _
  rw [bottRadius_block]
  rfl

theorem stageTransition_block_covariance (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n)
    (a : RealVec m) (f : Stage m) :
    stageTransition m n (stageAffineFunction u a f) =
      stageAffineFunction (realBlock u v) (leftCoordinateIncl m n a) (stageTransition m n f) := by
  apply ZeroAtInftyContinuousMap.ext
  intro z
  let e := stageAffineHomeo (realBlock u v) (leftCoordinateIncl m n a)
  obtain ⟨x,rfl⟩ := e.surjective z
  let y := splitStageCoordinates m n x
  let q := TensorProduct.congrIsometry (fockAction (complexifyCoordinates u))
    (fockAction (complexifyCoordinates v))
  change splitStageFunction (transitionFunction (stageAffineFunction u a f)) (e x) =
    stageFiberAction (realBlock u v) ((stageTransition m n f) (e.symm (e x)))
  rw [e.symm_apply_apply,splitStageFunction_apply]
  have he : splitStageCoordinates m n (e x) = splitBlockCoordinates u v a y :=
    splitStageCoordinates_block u v a x
  change splitSpinHom m n (transitionFunction (stageAffineFunction u a f) (splitStageCoordinates m n (e x))) =
    stageFiberAction (realBlock u v) (splitSpinHom m n (transitionFunction f y))
  rw [he,splitSpinHom_conj_block,transition_as_blend,transition_as_blend]
  apply congrArg (splitSpinHom m n)
  change spectralBlend (bottRadius (stageAffineHomeo v 0 y.1))
    (secondTensor (Fock m) (Fock n) (bottOp (stageAffineHomeo v 0 y.1)))
    (firstTensor (Fock m) (Fock n) (stageAffineFunction u a f (splitPositive (splitBlockCoordinates u v a y))))
    (firstTensor (Fock m) (Fock n) (stageAffineFunction u a f (splitNegative (splitBlockCoordinates u v a y)))) =
    q.conjStarAlgEquiv (spectralBlend (bottRadius y.1) (secondTensor (Fock m) (Fock n) (bottOp y.1))
      (firstTensor (Fock m) (Fock n) (f (splitPositive y))) (firstTensor (Fock m) (Fock n) (f (splitNegative y))))
  rw [bottRadius_block,splitPositive_block,splitNegative_block]
  change _ = q.conjStarAlgEquiv.toStarAlgHom _
  rw [starAlgHom_spectralBlend]
  have hf (z : StageSpace m) : stageAffineFunction u a f (stageAffineHomeo u a z) =
      stageFiberAction u (f z) := by
    change stageFiberAction u (f ((stageAffineHomeo u a).symm (stageAffineHomeo u a z))) = _
    rw [Homeomorph.symm_apply_apply]
  rw [hf,hf]
  change _ = spectralBlend _ (q.conjStarAlgEquiv (secondTensor _ _ _))
    (q.conjStarAlgEquiv (firstTensor _ _ _)) (q.conjStarAlgEquiv (firstTensor _ _ _))
  dsimp only [q]
  rw [tensorConj_second,tensorConj_first,tensorConj_first]
  rw [bottOp_coordinates_covariance]
  have h : stageAffineHomeo v 0 y.1 = (y.1.1,v y.1.2.1,v y.1.2.2) := by
    change (y.1.1,v y.1.2.1,v y.1.2.2+0) = _
    rw [add_zero]
  rw [h]
  rfl

end Bost.Amenable.HigsonKasparov
