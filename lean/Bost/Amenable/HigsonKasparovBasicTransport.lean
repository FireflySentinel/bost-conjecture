module

public import Bost.Amenable.HigsonKasparovBasicBlock
public import Bost.Amenable.HigsonKasparovStageProductPositive
public import Bost.Amenable.HigsonKasparovDeformationTransport
public import Bost.Amenable.HigsonKasparovBottLift

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open FockSpace TensorHilbert Deformation Schrodinger

variable {m n k : ℕ}

theorem symm_conj_eq_conj {X Y W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (S : X ≃ₗᵢ[ℂ] Y)
    (Z : W ≃ₗᵢ[ℂ] X) (A : Y →L[ℂ] Y) (T : W →L[ℂ] W)
    (h : ∀ η,A (S (Z η))=S (Z (T η))) : S.symm.conjStarAlgEquiv A=Z.conjStarAlgEquiv T := by
  refine ContinuousLinearMap.ext fun χ => ?_
  change S.symm (A (S χ))=Z (T (Z.symm χ))
  have h₁ := h (Z.symm χ)
  rw [Z.apply_symm_apply] at h₁
  rw [h₁,S.symm_apply_apply]

theorem stagePositiveOperator_scalar (a : Time) (f : C₀(ℝ,ℂ))
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (z : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m))
    (hz : ∀ t i j,z t i j=f t • M i j) (t : ℝ) :
    stagePositiveOperator a z t=f t • matrixAtTime a M := by
  refine ContinuousLinearMap.ext fun ψ => PiLp.ext fun i => ?_
  change stagePositiveOperator a z t ψ i=f t • (matrixAtTime a M ψ i)
  rw [stagePositiveOperator_apply_sum,matrixAtTime_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hz,map_smul]
  rfl

theorem matrixAtTime_eq_zero (a : Time)
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (hM : ∀ i j,evaluationTime a (M i j)=0) : matrixAtTime a M=0 := by
  refine ContinuousLinearMap.ext fun ψ => PiLp.ext fun i => ?_
  rw [matrixAtTime_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hM]
  rfl

theorem blockIsometry_fockSplitReal (ec : RealVec (m+n) ≃ₗᵢ[ℝ] RealVec k) (b : RealVec k)
    (ξ : TensorFock (RealVec m) (RealVec n)) :
    blockIsometry ((realSplitting m n).symm.trans ec) b ξ=
      translation b (secondQuantizationEquiv ec ((fockSplitReal m n).symm ξ)) := by
  refine congrArg (translation b) ?_
  change secondQuantization ((realSplitting m n).symm.trans ec).toLinearIsometry
      (split.symm ξ)=
    secondQuantization ec.toLinearIsometry
      (secondQuantization (realSplitting m n).symm.toLinearIsometry (split.symm ξ))
  rw [secondQuantization_comp]
  rfl

theorem conj_bottLift (a : Time) (g : C₀(ℝ,ℂ)) (t : ℝ) :
    (schrodingerAt n a a.property.1).symm.conjStarAlgEquiv
        (stagePositiveOperator a (bottLift n g) t)=
      (stageDirac n a.val).oddTransform.fieldHom g t := by
  rw [stagePositiveOperator_bottLift]
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (schrodingerAt n a a.property.1).symm (schrodingerAt n a a.property.1
    ((stageDirac n a.val).oddTransform.fieldHom g t
      ((schrodingerAt n a a.property.1).symm (schrodingerAt n a a.property.1 ξ))))=_
  rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]

theorem schrodinger_stageProduct (a : Time)
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (g : C₀(ℝ,ℂ)) (t : ℝ) (η : TensorFock (RealVec m) (RealVec n)) :
    (schrodingerAt (m+n) a a.property.1).symm
        (stagePositiveOperator a (stageProduct M (bottLift n g)) t
          (schrodingerAt (m+n) a a.property.1 ((fockSplitReal m n).symm η)))=
      (fockSplitReal m n).symm (tensorOp
        ((schrodingerAt m a a.property.1).symm.conjStarAlgEquiv (matrixAtTime a M))
        ((stageDirac n a.val).oddTransform.fieldHom g t) η) := by
  have h := DFunLike.congr_fun (conj_stagePositive_product (m:=m) (k:=n) a M
    (bottLift n g) t) ((fockSplitReal m n).symm η)
  rw [conj_bottLift] at h
  refine h.trans ?_
  change (fockSplitReal m n).symm (tensorOp
    ((schrodingerAt m a a.property.1).symm.conjStarAlgEquiv (matrixAtTime a M))
    ((stageDirac n a.val).oddTransform.fieldHom g t)
    (fockSplitReal m n ((fockSplitReal m n).symm η)))=_
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem conj_transport_product (e : RealVec (m+n) ≃ᵃⁱ[ℝ] RealVec k) (a : Time)
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (g : C₀(ℝ,ℂ)) (y : SuspendedMatrixDeformation (StageMatrixIndex k) (RealVec k))
    (t : ℝ)
    (hy : ∀ ψ : Fock (RealVec (m+n)),
      stagePositiveOperator a y t (schrodingerAt k a a.property.1
          (translation ((Real.sqrt a)⁻¹ • e 0)
            (secondQuantizationEquiv e.linearIsometryEquiv ψ)))=
        schrodingerAt k a a.property.1 (translation ((Real.sqrt a)⁻¹ • e 0)
          (secondQuantizationEquiv e.linearIsometryEquiv
            ((schrodingerAt (m+n) a a.property.1).symm
              (stagePositiveOperator a (stageProduct M (bottLift n g)) t
                (schrodingerAt (m+n) a a.property.1 ψ)))))) :
    (schrodingerAt k a a.property.1).symm.conjStarAlgEquiv (stagePositiveOperator a y t)=
      (blockIsometry ((realSplitting m n).symm.trans e.linearIsometryEquiv)
        ((Real.sqrt a)⁻¹ • e 0)).conjStarAlgEquiv
        (tensorOp ((schrodingerAt m a a.property.1).symm.conjStarAlgEquiv (matrixAtTime a M))
          ((stageDirac n a.val).oddTransform.fieldHom g t)) := by
  refine symm_conj_eq_conj _ _ _ _ fun η => ?_
  rw [blockIsometry_fockSplitReal,blockIsometry_fockSplitReal,hy,schrodinger_stageProduct]

end Bost.Amenable.HigsonKasparov
