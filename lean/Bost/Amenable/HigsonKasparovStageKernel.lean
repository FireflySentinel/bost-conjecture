module

public import Bost.Amenable.HigsonKasparovStageCore
public import Bost.Amenable.HigsonKasparovClosedSum

@[expose] public noncomputable section

open Set Filter Topology OAI.WeakPureInfiniteness
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation ContinuousField Bost.Analytic

section Generic

variable {X A B : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  (φ : A →⋆ₙₐ[ℂ] B)

theorem closedKernel_val (a : closedKernel φ) : φ a.val=0 := a.property

theorem mem_closedKernel_of (a : A) (h : φ a=0) : a ∈ closedKernel φ := h

instance closedKernelCStar : NonUnitalCStarAlgebra (closedKernel φ) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (closedKernel φ)
    (h_closed := isClosed_closedKernel φ)

def kernelInclusion (K : NonUnitalStarSubalgebra ℂ C₀(X,A))
    (hK : ∀ s : C₀(X,A),(∀ t,φ (s t)=0) → s ∈ K) (z : C₀(X,closedKernel φ)) : K :=
  ⟨⟨⟨fun t => (z t).val,continuous_subtype_val.comp (map_continuous z)⟩,
      (continuous_subtype_val.tendsto 0).comp (ZeroAtInftyContinuousMapClass.zero_at_infty z)⟩,
    hK _ fun t => closedKernel_val φ (z t)⟩

theorem mem_of_kernelGenerators [T2Space X] [LocallyCompactSpace X] {S : Type*}
    [NonUnitalCStarAlgebra S] (K : NonUnitalStarSubalgebra ℂ C₀(X,A))
    (hK : ∀ s : C₀(X,A),(∀ t,φ (s t)=0) → s ∈ K) (hK' : ∀ s ∈ K,∀ t,φ (s t)=0)
    (Φ : K →⋆ₙₐ[ℂ] S) (C : Set S) (hC : IsClosed C)
    (hCadd : ∀ a ∈ C,∀ b ∈ C,a+b ∈ C)
    (h : ∀ (g : C₀(X,ℂ)) (M : closedKernel φ),
      Φ (kernelInclusion φ K hK (scalarCoefficientSection g M)) ∈ C)
    (x : K) : Φ x ∈ C := by
  have hx (t : X) : x.val t ∈ closedKernel φ :=
    mem_closedKernel_of _ _ (hK' _ x.property t)
  let z : C₀(X,closedKernel φ) :=
    ⟨⟨fun t => ⟨x.val t,hx t⟩,(map_continuous x.val).subtype_mk _⟩,
      tendsto_subtype_rng.mpr (ZeroAtInftyContinuousMapClass.zero_at_infty x.val)⟩
  have hKc : IsClosed (K : Set C₀(X,A)) := by
    have h₀ : (K : Set C₀(X,A))=⋂ t,{s : C₀(X,A) | φ (s t)=0} := by
      ext s
      rw [mem_iInter]
      exact ⟨fun hs => hK' s hs,hK s⟩
    rw [h₀]
    refine isClosed_iInter fun t => isClosed_eq ?_ continuous_const
    exact (nonUnitalStarHom_continuous φ).comp
      ((continuous_eval_const (F:=X →ᵇ A) t).comp ZeroAtInftyContinuousMap.isometry_toBCF.continuous)
  let _ : NonUnitalCStarAlgebra K :=
    NonUnitalStarSubalgebra.nonUnitalCStarAlgebra K (h_closed := hKc)
  have hΦ : Continuous Φ := nonUnitalStarHom_continuous Φ
  have hΦadd (a b : K) : Φ (a+b)=Φ a+Φ b := map_add Φ a b
  have hz : kernelInclusion φ K hK z=x :=
    Subtype.ext (ZeroAtInftyContinuousMap.ext fun t => rfl)
  have hc : Continuous (kernelInclusion φ K hK) := by
    refine (LipschitzWith.of_dist_le_mul (K:=1) fun a b => ?_).continuous
    rw [NNReal.coe_one,one_mul,Subtype.dist_eq,
      ← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist,← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun t => ?_
    exact BoundedContinuousFunction.dist_coe_le_dist (f:=a.toBCF) (g:=b.toBCF) t
  have hadd (a b : C₀(X,closedKernel φ)) :
      kernelInclusion φ K hK (a+b)=kernelInclusion φ K hK a+kernelInclusion φ K hK b :=
    Subtype.ext (ZeroAtInftyContinuousMap.ext fun t => rfl)
  rw [← hz]
  exact map_mem_of_elementary (fun w => Φ (kernelInclusion φ K hK w)) (hΦ.comp hc)
    (fun a b => by rw [hadd,hΦadd]) C hC hCadd h z

end Generic

attribute [local irreducible] finiteAffineDim

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

abbrev endKernel (m : ℕ) :=
  closedKernel (matrixEvaluateAt (I:=StageMatrixIndex m) (E:=RealVec m) endTime)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (P : FiniteAffineStage H)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem mem_stageCore_of (s : StageDeformation P)
    (hs : ∀ t,matrixEvaluateAt (I:=StageMatrixIndex (finiteAffineDim H P))
      (E:=RealVec (finiteAffineDim H P)) endTime (s t)=0) : s ∈ stageCore P :=
  show suspendedMatrixEvaluateAt (I:=StageMatrixIndex (finiteAffineDim H P))
    (E:=RealVec (finiteAffineDim H P)) endTime s=0 from ZeroAtInftyContinuousMap.ext hs

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem eval_of_mem_stageCore (s : StageDeformation P) (hs : s ∈ stageCore P) (t : ℝ) :
    matrixEvaluateAt (I:=StageMatrixIndex (finiteAffineDim H P))
      (E:=RealVec (finiteAffineDim H P)) endTime (s t)=0 :=
  congrArg (fun f => f t) (show suspendedMatrixEvaluateAt (I:=StageMatrixIndex (finiteAffineDim H P))
    (E:=RealVec (finiteAffineDim H P)) endTime s=0 from hs)

abbrev endInclusion (z : C₀(ℝ,endKernel (finiteAffineDim H P))) : stageCore P :=
  kernelInclusion (matrixEvaluateAt (I:=StageMatrixIndex (finiteAffineDim H P))
    (E:=RealVec (finiteAffineDim H P)) endTime) (stageCore P) (mem_stageCore_of P) z

end Bost.Amenable.HigsonKasparov
