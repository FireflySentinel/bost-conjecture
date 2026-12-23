module

public import Bost.Amenable.HigsonKasparovDeformationStage
public import Bost.Amenable.HigsonKasparovExteriorSplit

@[expose] public noncomputable section

open Filter Topology Set ContinuousLinearMap
open scoped ZeroAtInfty TensorProduct

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable {m k : ℕ}

theorem fockJoin_apply_coord (a : Fock m) (b : Fock k) (U : Finset (Fin m)) (V : Finset (Fin k)) :
    fockJoin m k (a ⊗ₜ[ℂ] b) (fockIndexJoin m k (U,V))=a U*b V := by
  have h : (EuclideanSpace.proj (𝕜:=ℂ) (fockIndexJoin m k (U,V))).toLinearMap ∘ₗ
      (fockJoin m k).toLinearEquiv.toLinearMap=
      TensorProduct.lift (LinearMap.mk₂ ℂ (fun (a : Fock m) (b : Fock k) => a U*b V)
        (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => mul_assoc _ _ _)
        (fun _ _ _ => mul_add _ _ _) (fun _ _ _ => mul_left_comm _ _ _)) := by
    apply ((EuclideanSpace.basisFun (Finset (Fin m)) ℂ).tensorProduct
      (EuclideanSpace.basisFun (Finset (Fin k)) ℂ)).toBasis.ext
    rintro ⟨I,J⟩
    simp only [OrthonormalBasis.coe_toBasis,OrthonormalBasis.tensorProduct_apply,
      EuclideanSpace.basisFun_apply]
    change fockJoin m k (eK I ⊗ₜ[ℂ] eK J) (fockIndexJoin m k (U,V))=eK I U*eK J V
    rw [fockJoin_apply]
    simp only [eK,PiLp.single_apply,(fockIndexJoin m k).injective.eq_iff,Prod.mk.injEq,ite_and,
      mul_ite,mul_zero,mul_one]
    split_ifs <;> rfl
  exact congrArg (fun L => L (a ⊗ₜ[ℂ] b)) h

theorem spinOperatorEquiv_apply_eK (A : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ)
    (U U' : StageMatrixIndex m) : spinOperatorEquiv m A (eK U) U'=A U' U := by
  change (Matrix.toEuclideanCLM (𝕜:=ℂ) (CStarMatrix.ofMatrixStarAlgEquiv.symm A)
    (eK U)).ofLp U'=A U' U
  rw [Matrix.ofLp_toEuclideanCLM]
  change (CStarMatrix.ofMatrixStarAlgEquiv.symm A).mulVec (Pi.single U 1) U'=A U' U
  rw [Matrix.mulVec_single_one]
  rfl

theorem spinOperatorEquiv_product
    (A : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ)
    (B : CStarMatrix (StageMatrixIndex k) (StageMatrixIndex k) ℂ) :
    spinOperatorEquiv (m+k) (CStarMatrix.ofMatrix fun i j =>
      A ((fockIndexJoin m k).symm i).1 ((fockIndexJoin m k).symm j).1*
        B ((fockIndexJoin m k).symm i).2 ((fockIndexJoin m k).symm j).2)=
      splitSpinHom m k (firstTensor (Fock m) (Fock k) (spinOperatorEquiv m A)*
        secondTensor (Fock m) (Fock k) (spinOperatorEquiv k B)) := by
  refine (spinConjugate_eq (fockTensor_ext fun U V => ?_)).symm
  refine PiLp.ext fun W => ?_
  obtain ⟨⟨U',V'⟩,rfl⟩ := (fockIndexJoin m k).surjective W
  change spinOperatorEquiv (m+k) _ (fockJoin m k (eK U ⊗ₜ[ℂ] eK V)) (fockIndexJoin m k (U',V'))=
    fockJoin m k (spinOperatorEquiv m A (eK U) ⊗ₜ[ℂ] spinOperatorEquiv k B (eK V))
      (fockIndexJoin m k (U',V'))
  rw [fockJoin_apply_coord,fockJoin_apply,spinOperatorEquiv_apply_eK,spinOperatorEquiv_apply_eK,
    spinOperatorEquiv_apply_eK]
  change A ((fockIndexJoin m k).symm (fockIndexJoin m k (U',V'))).1
      ((fockIndexJoin m k).symm (fockIndexJoin m k (U,V))).1*
    B ((fockIndexJoin m k).symm (fockIndexJoin m k (U',V'))).2
      ((fockIndexJoin m k).symm (fockIndexJoin m k (U,V))).2=A U' U*B V' V
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem splitSpectralEval_smul {n : ℕ} (z : SplitStageSpace m n) (A : SpinOps m) (a b : ℂ) :
    splitSpectralEval z (a • A,b • A)=firstTensor (Fock m) (Fock n) A*
      secondTensor (Fock m) (Fock n) (bottSpectralEval z.1 (a,b)) := by
  rw [splitSpectralEval_apply,bottSpectralEval_apply]
  have hc (c : ℂ) : firstTensor (Fock m) (Fock n) (c • A)=
      firstTensor (Fock m) (Fock n) A*secondTensor (Fock m) (Fock n) (algebraMap ℂ (SpinOps n) c) := by
    rw [AlgHomClass.commutes,← Algebra.commutes,map_smul,Algebra.smul_def]
  split_ifs with h
  · exact hc b
  · have hp : positiveSpectralPart (bottRadius z.1) (splitBottOp z)=
        secondTensor (Fock m) (Fock n) (positiveSpectralPart (bottRadius z.1) (bottOp z.1)) := by
      simp only [positiveSpectralPart,splitBottOp]
      rw [← Complex.coe_smul (1/2 : ℝ),← Complex.coe_smul (bottRadius z.1)⁻¹,
        ← Complex.coe_smul (1/2 : ℝ),← Complex.coe_smul (bottRadius z.1)⁻¹,map_smul,map_add,
        map_one,map_smul]
    have hcomm (T : SpinOps n) : secondTensor (Fock m) (Fock n) T*firstTensor (Fock m) (Fock n) A=
        firstTensor (Fock m) (Fock n) A*secondTensor (Fock m) (Fock n) T :=
      (tensorHoms_commute (Fock m) (Fock n) A T).eq
    rw [hp,hc a,hc b,← map_one (secondTensor (Fock m) (Fock n)),← map_sub,map_add,map_mul,
      map_mul,mul_add,← mul_assoc,hcomm,mul_assoc,← mul_assoc (secondTensor _ _ _),hcomm,mul_assoc]

end Bost.Amenable.HigsonKasparov
