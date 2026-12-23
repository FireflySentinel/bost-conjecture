module

public import Bost.Amenable.HigsonKasparovStageCore
public import Bost.Amenable.HigsonKasparovDeformationStage
public import Bost.Amenable.HigsonKasparovContinuousField
public import Bost.Amenable.HigsonKasparovConjugation

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap Metric
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H) (P : FiniteAffineStage H)

theorem norm_c0_of_pointwise {X A B : Type*} [TopologicalSpace X] [NormedAddCommGroup A]
    [NormedAddCommGroup B] (u : C₀(X,A)) (v : C₀(X,B)) (huv : ∀ t,‖u t‖=‖v t‖) : ‖u‖=‖v‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f:=u),
    ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f:=v)]
  refine le_antisymm ?_ ?_
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun t => ?_
    exact (huv t).le.trans (v.toBCF.norm_coe_le_norm t)
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun t => ?_
    exact (huv t).ge.trans (u.toBCF.norm_coe_le_norm t)

theorem norm_matrixOperatorEquiv {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [Fintype I] [PartialOrder (V →L[ℂ] V)] [StarOrderedRing (V →L[ℂ] V)]
    [DecidableEq I] (M : CStarMatrix I I (V →L[ℂ] V)) :
    ‖(matrixOperatorEquiv (I:=I) (V:=V)) M‖=‖M‖ := by
  exact NonUnitalStarAlgHom.norm_map (matrixOperatorEquiv (I:=I) (V:=V)).toStarAlgHom.toNonUnitalStarAlgHom
    (matrixOperatorEquiv (I:=I) (V:=V)).injective M

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem deformationStagePositive_eq (a : Time) (x : StageDeformation P) :
    deformationStagePositive (finiteAffineDim H P) a x=
      mapDeformationC0 (matrixOperatorEquiv (I:=StageMatrixIndex (finiteAffineDim H P))
        (V:=Deformation.L2 (RealVec (finiteAffineDim H P)))).toStarAlgHom.toNonUnitalStarAlgHom
        (suspendedMatrixEvaluateAt a x) :=
  ZeroAtInftyContinuousMap.ext fun _ => rfl

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem norm_deformationStagePositive (a : Time) (x : StageDeformation P) :
    ‖deformationStagePositive (finiteAffineDim H P) a x‖=
      ‖suspendedMatrixEvaluateAt (I:=StageMatrixIndex (finiteAffineDim H P))
        (E:=RealVec (finiteAffineDim H P)) a x‖ :=
  norm_c0_of_pointwise _ _ fun t => norm_matrixOperatorEquiv
    (suspendedMatrixEvaluateAt (I:=StageMatrixIndex (finiteAffineDim H P))
      (E:=RealVec (finiteAffineDim H P)) a x t)

theorem norm_c0_uncurry {Z W D : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    [NormedAddCommGroup D] (e : Z ≃ₜ ℝ × W) (g : C₀(Z,D)) (v : C₀(ℝ,C₀(W,D)))
    (h : ∀ z,g z=v (e z).1 (e z).2) : ‖g‖=‖v‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f:=g),
    ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f:=v)]
  refine le_antisymm ?_ ?_
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun z => ?_
    change ‖g z‖ ≤ ‖v.toBCF‖
    rw [h]
    refine le_trans ?_ (v.toBCF.norm_coe_le_norm (e z).1)
    change ‖v (e z).1 (e z).2‖ ≤ ‖v (e z).1‖
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f:=v (e z).1)]
    exact (v (e z).1).toBCF.norm_coe_le_norm (e z).2
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun t => ?_
    change ‖v t‖ ≤ ‖g.toBCF‖
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f:=v t)]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun w => ?_
    refine le_trans (le_of_eq ?_) (g.toBCF.norm_coe_le_norm (e.symm (t,w)))
    change ‖v t w‖=‖g (e.symm (t,w))‖
    rw [h,Homeomorph.apply_symm_apply]

theorem norm_c0CStarMatrix_spin {X I B D : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [Fintype I] [DecidableEq I] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra D] (φ : CStarMatrix I I B →⋆ₙₐ[ℂ] D) (hφ : Function.Injective φ)
    [PartialOrder C₀(X,B)] [StarOrderedRing C₀(X,B)] (M : CStarMatrix I I C₀(X,B)) :
    ‖c0CStarMatrixMap (X:=X) φ M‖=‖M‖ := by
  refine NonUnitalStarAlgHom.norm_map (c0CStarMatrixMap (X:=X) φ) (fun u v huv => ?_) M
  refine CStarMatrix.ext fun i j => ZeroAtInftyContinuousMap.ext fun w => ?_
  have h₁ := hφ (congrArg (fun f : C₀(X,D) => f w) huv)
  exact congrArg (fun N : CStarMatrix I I B => N i j) h₁

theorem norm_suspendedMatrixPoint {X Z I A B D : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [TopologicalSpace Z] [Fintype I] [DecidableEq I] [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra D]
    (ev : A →⋆ₙₐ[ℂ] C₀(X,B)) (φ : CStarMatrix I I B →⋆ₙₐ[ℂ] D) (hφ : Function.Injective φ)
    (e : Z ≃ₜ ℝ × X) [PartialOrder C₀(X,B)] [StarOrderedRing C₀(X,B)]
    (x : C₀(ℝ,CStarMatrix I I A)) :
    ‖suspendedMatrixPoint ev φ e x‖=‖mapDeformationC0 (X:=ℝ) (CStarMatrix.mapₙₐ (n:=I) ev) x‖ := by
  let y := mapDeformationC0 (X:=ℝ) (CStarMatrix.mapₙₐ (n:=I) ev) x
  let v := mapDeformationC0 (X:=ℝ) (c0CStarMatrixMap (X:=X) φ) y
  have h₁ : ‖suspendedMatrixPoint ev φ e x‖=‖v‖ :=
    norm_c0_uncurry e _ v fun _ => rfl
  rw [h₁]
  exact norm_c0_of_pointwise _ _ fun t => norm_c0CStarMatrix_spin φ hφ (y t)

theorem suspendedMatrixPoint_eq_of_eq {X Z I A B D : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [TopologicalSpace Z] [Fintype I] [DecidableEq I] [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra D]
    (ev : A →⋆ₙₐ[ℂ] C₀(X,B)) (φ : CStarMatrix I I B →⋆ₙₐ[ℂ] D) (hφ : Function.Injective φ)
    (e : Z ≃ₜ ℝ × X) [PartialOrder C₀(X,B)] [StarOrderedRing C₀(X,B)]
    (x y : C₀(ℝ,CStarMatrix I I A))
    (h : mapDeformationC0 (X:=ℝ) (CStarMatrix.mapₙₐ (n:=I) ev) x=
      mapDeformationC0 (X:=ℝ) (CStarMatrix.mapₙₐ (n:=I) ev) y) :
    suspendedMatrixPoint ev φ e x=suspendedMatrixPoint ev φ e y := by
  have h₁ := norm_suspendedMatrixPoint ev φ hφ e (x-y)
  rw [map_sub,map_sub,h,sub_self,norm_zero] at h₁
  exact eq_of_sub_eq_zero (norm_le_zero_iff.mp h₁.le)

end Bost.Amenable.HigsonKasparov
