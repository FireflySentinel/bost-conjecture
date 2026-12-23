module

public import Bost.Amenable.HigsonKasparovSchrodingerSumFock
public import Bost.Amenable.HigsonKasparovStageProduct
public import Bost.Amenable.HigsonKasparovDeformationPositive

@[expose] public noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace TensorProduct ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open FockSpace Deformation Schrodinger

variable {m k : ℕ}

def matrixAtTime (a : Time)
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m))) :
    HS m m →L[ℂ] HS m m :=
  Bost.KK.BottDirac.opMatrix (𝕜:=ℂ) fun i j => evaluationTime a (M i j)

theorem matrixAtTime_apply (a : Time)
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (ψ : HS m m) (i : StageMatrixIndex m) :
    matrixAtTime a M ψ i=∑ j,evaluationTime a (M i j) (ψ j) :=
  Bost.KK.BottDirac.opMatrix_apply _ ψ i

theorem stagePositiveOperator_apply_sum (a : Time)
    (x : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m)) (s : ℝ) (ψ : HS m m)
    (i : StageMatrixIndex m) :
    stagePositiveOperator a x s ψ i=∑ j,evaluationTime a (x s i j) (ψ j) :=
  Bost.KK.BottDirac.opMatrix_apply _ ψ i

theorem sum_l2Tensor_pure {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (e : E ≃ₗᵢ[ℝ] WithLp 2 (V × W)) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → Deformation.L2 V) (g : κ → Deformation.L2 W) :
    ∑ i,∑ j,l2Tensor e (TensorHilbert.pure (f i) (g j))=
      l2Tensor e (TensorHilbert.pure (∑ i,f i) (∑ j,g j)) := by
  have h₁ (i : ι) : ∑ j,TensorHilbert.pure (f i) (g j)=TensorHilbert.pure (f i) (∑ j,g j) :=
    (map_sum (pureRight (f i)) g Finset.univ).symm
  have h₂ : ∑ i,TensorHilbert.pure (f i) (∑ j,g j)=
      TensorHilbert.pure (∑ i,f i) (∑ j,g j) :=
    (map_sum (pureLeft (∑ j,g j)) f Finset.univ).symm
  rw [← h₂]
  simp only [← h₁,map_sum]

theorem evaluationTime_deformationTensor_pure {V W E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W]
    [BorelSpace W] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗᵢ[ℝ] WithLp 2 (V × W)) (a : Time)
    (x : DeformationAlgebra V) (y : DeformationAlgebra W) (f : Deformation.L2 V)
    (g : Deformation.L2 W) :
    evaluationTime a (deformationTensor e x y) (l2Tensor e (TensorHilbert.pure f g))=
      l2Tensor e (TensorHilbert.pure (evaluationTime a x f) (evaluationTime a y g)) := by
  rw [evaluationTime_deformationTensor,operatorTensor_pure]

theorem stageProduct_entry
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (N : SuspendedMatrixDeformation (StageMatrixIndex k) (RealVec k)) (s : ℝ)
    (i j : StageMatrixIndex (m+k)) :
    stageProduct M N s i j=deformationTensor (realSplitting m k)
      (M ((fockIndexJoin m k).symm i).1 ((fockIndexJoin m k).symm j).1)
      (N s ((fockIndexJoin m k).symm i).2 ((fockIndexJoin m k).symm j).2) := rfl

theorem stagePositive_product (a : Time)
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (N : SuspendedMatrixDeformation (StageMatrixIndex k) (RealVec k)) (s : ℝ)
    (ξ : Fock (RealVec m)) (η : Fock (RealVec k)) :
    stagePositiveOperator a (stageProduct M N) s
        (schrodingerAt (m+k) a a.property.1
          ((fockSplitReal m k).symm (TensorHilbert.pure ξ η)))=
      schrodingerAt (m+k) a a.property.1 ((fockSplitReal m k).symm (TensorHilbert.pure
        ((schrodingerAt m a a.property.1).symm
          (matrixAtTime a M (schrodingerAt m a a.property.1 ξ)))
        ((schrodingerAt k a a.property.1).symm
          (stagePositiveOperator a N s (schrodingerAt k a a.property.1 η))))) := by
  refine PiLp.ext fun i => ?_
  obtain ⟨⟨I,J⟩,rfl⟩ := (fockIndexJoin m k).surjective i
  have h (K : Finset (Fin m)) (L : Finset (Fin k)) :
      evaluationTime a (stageProduct M N s (fockIndexJoin m k (I,J)) (fockIndexJoin m k (K,L)))
        (schrodingerAt (m+k) a a.property.1
          ((fockSplitReal m k).symm (TensorHilbert.pure ξ η)) (fockIndexJoin m k (K,L)))=
      l2Tensor (realSplitting m k) (TensorHilbert.pure
        (evaluationTime a (M I K) (schrodingerAt m a a.property.1 ξ K))
        (evaluationTime a (N s J L) (schrodingerAt k a a.property.1 η L))) := by
    have he : stageProduct M N s (fockIndexJoin m k (I,J)) (fockIndexJoin m k (K,L))=
        deformationTensor (realSplitting m k) (M I K) (N s J L) := by
      exact (stageProduct_entry M N s _ _).trans (congrArg₂
        (fun p q : Finset (Fin m) × Finset (Fin k) =>
          deformationTensor (realSplitting m k) (M p.1 q.1) (N s p.2 q.2))
        ((fockIndexJoin m k).symm_apply_apply (I,J))
        ((fockIndexJoin m k).symm_apply_apply (K,L)))
    refine (congrArg₂ (fun (T : DeformationAlgebra (RealVec (m+k)))
      (v : Deformation.L2 (RealVec (m+k))) => evaluationTime a T v) he
      (schrodingerAt_split a.property.1 ξ η K L)).trans ?_
    exact evaluationTime_deformationTensor_pure (realSplitting m k) a (M I K) (N s J L) _ _
  refine (stagePositiveOperator_apply_sum a (stageProduct M N) s _ _).trans ?_
  refine ((fockIndexJoin m k).sum_comp fun q =>
    evaluationTime a (stageProduct M N s (fockIndexJoin m k (I,J)) q)
      (schrodingerAt (m+k) a a.property.1
        ((fockSplitReal m k).symm (TensorHilbert.pure ξ η)) q)).symm.trans ?_
  refine (Fintype.sum_prod_type _).trans ?_
  refine (Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => h K L).trans ?_
  refine Eq.trans ?_ (schrodingerAt_split a.property.1 _ _ I J).symm
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  rw [matrixAtTime_apply,stagePositiveOperator_apply_sum]
  exact sum_l2Tensor_pure (realSplitting m k)
    (fun K => evaluationTime a (M I K) (schrodingerAt m a a.property.1 ξ K))
    (fun L => evaluationTime a (N s J L) (schrodingerAt k a a.property.1 η L))

theorem conj_stagePositive_product (a : Time)
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (N : SuspendedMatrixDeformation (StageMatrixIndex k) (RealVec k)) (s : ℝ) :
    (schrodingerAt (m+k) a a.property.1).symm.conjStarAlgEquiv
        (stagePositiveOperator a (stageProduct M N) s)=
      (fockSplitReal m k).symm.conjStarAlgEquiv (TensorHilbert.tensorOp
        ((schrodingerAt m a a.property.1).symm.conjStarAlgEquiv (matrixAtTime a M))
        ((schrodingerAt k a a.property.1).symm.conjStarAlgEquiv
          (stagePositiveOperator a N s))) := by
  let Φ := (fockSplitReal m k).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h : ((schrodingerAt (m+k) a a.property.1).symm.conjStarAlgEquiv
        (stagePositiveOperator a (stageProduct M N) s)).comp Φ=
      Φ.comp (TensorHilbert.tensorOp
        ((schrodingerAt m a a.property.1).symm.conjStarAlgEquiv (matrixAtTime a M))
        ((schrodingerAt k a a.property.1).symm.conjStarAlgEquiv
          (stagePositiveOperator a N s))) := by
    refine TensorHilbert.ext_pure fun ξ η => ?_
    change (schrodingerAt (m+k) a a.property.1).symm (stagePositiveOperator a (stageProduct M N) s
        (schrodingerAt (m+k) a a.property.1
          ((fockSplitReal m k).symm (TensorHilbert.pure ξ η))))=
      (fockSplitReal m k).symm (TensorHilbert.tensorOp
        ((schrodingerAt m a a.property.1).symm.conjStarAlgEquiv (matrixAtTime a M))
        ((schrodingerAt k a a.property.1).symm.conjStarAlgEquiv
          (stagePositiveOperator a N s)) (TensorHilbert.pure ξ η))
    rw [stagePositive_product,LinearIsometryEquiv.symm_apply_apply,TensorHilbert.tensorOp_pure]
    rfl
  apply ContinuousLinearMap.ext
  intro x
  have hx := congrArg (fun L => L (fockSplitReal m k x)) h
  change (schrodingerAt (m+k) a a.property.1).symm.conjStarAlgEquiv
      (stagePositiveOperator a (stageProduct M N) s)
      ((fockSplitReal m k).symm (fockSplitReal m k x))=
    (fockSplitReal m k).symm (TensorHilbert.tensorOp
      ((schrodingerAt m a a.property.1).symm.conjStarAlgEquiv (matrixAtTime a M))
      ((schrodingerAt k a a.property.1).symm.conjStarAlgEquiv (stagePositiveOperator a N s))
      (fockSplitReal m k x)) at hx
  rwa [LinearIsometryEquiv.symm_apply_apply] at hx

end Bost.Amenable.HigsonKasparov
