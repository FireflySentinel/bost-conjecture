module

public import Bost.Amenable.HigsonKasparovProposition58

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {G : Type*} [Group G] {h : CompactWeight H}
  {A : AffineData H G}

theorem operator_eq_zero_of_transport {E F K L : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup K]
    [NormedSpace ℂ K] [NormedAddCommGroup L] [NormedSpace ℂ L] (S : E ≃ₗᵢ[ℂ] K)
    (S' : F ≃ₗᵢ[ℂ] L) (U : E ≃ₗᵢ[ℂ] F) (T : K →L[ℂ] K) (T' : L →L[ℂ] L) (hT : T=0)
    (h : ∀ ψ,T' (S' (U ψ))=S' (U (S.symm (T (S ψ))))) : T'=0 := by
  refine ContinuousLinearMap.ext fun φ => ?_
  obtain ⟨ψ,hψ⟩ := U.surjective (S'.symm φ)
  have h₁ := h ψ
  rw [hψ,S'.apply_symm_apply,hT,zero_apply,map_zero,map_zero,map_zero] at h₁
  exact h₁

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem stagePositiveOperator_endTime (P : FiniteAffineStage H) (x : stageCore P) (s : ℝ) :
    stagePositiveOperator (m:=finiteAffineDim H P) endTime x.val s=0 := by
  have h := stagePositive_endTime P x.val x.property
  exact congrArg (fun f => f s) h

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem mem_stageCore_of_operator_eq_zero (P : FiniteAffineStage H) (x : StageDeformation P)
    (h : ∀ s,stagePositiveOperator (m:=finiteAffineDim H P) endTime x s=0) : x ∈ stageCore P := by
  refine ZeroAtInftyContinuousMap.ext fun s => ?_
  have h₁ : (matrixOperatorEquiv (I:=StageMatrixIndex (finiteAffineDim H P))
      (V:=Deformation.L2 (RealVec (finiteAffineDim H P))))
        (matrixEvaluateAt (I:=StageMatrixIndex (finiteAffineDim H P))
          (E:=RealVec (finiteAffineDim H P)) endTime (x s))=0 := h s
  exact (matrixOperatorEquiv (I:=StageMatrixIndex (finiteAffineDim H P))
    (V:=Deformation.L2 (RealVec (finiteAffineDim H P)))).injective
      (h₁.trans (map_zero _).symm)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem moved_mem_stageCore (g : G) (P : FiniteAffineStage H) (x : stageCore P)
    (y : StageDeformation (finiteAffineMove A g P))
    (hrel : ∀ (s : ℝ) (ψ : Fock (RealVec (finiteAffineDim H P))),
      stagePositiveOperator endTime y s
          (Schrodinger.schrodingerAt (finiteAffineDim H (finiteAffineMove A g P)) endTime
            endTime.property.1 (normalUnitary A g P (positiveTime endTime) ψ))=
        Schrodinger.schrodingerAt (finiteAffineDim H (finiteAffineMove A g P)) endTime
          endTime.property.1 (normalUnitary A g P (positiveTime endTime)
            ((Schrodinger.schrodingerAt (finiteAffineDim H P) endTime endTime.property.1).symm
              (stagePositiveOperator endTime x.val s
                (Schrodinger.schrodingerAt (finiteAffineDim H P) endTime endTime.property.1 ψ))))) :
    y ∈ stageCore (finiteAffineMove A g P) :=
  mem_stageCore_of_operator_eq_zero _ y fun s => operator_eq_zero_of_transport
    (Schrodinger.schrodingerAt (finiteAffineDim H P) endTime endTime.property.1)
    (Schrodinger.schrodingerAt (finiteAffineDim H (finiteAffineMove A g P)) endTime
      endTime.property.1)
    (normalUnitary A g P (positiveTime endTime)) (stagePositiveOperator endTime x.val s)
    (stagePositiveOperator endTime y s) (stagePositiveOperator_endTime P x s) (hrel s)

end Bost.Amenable.HigsonKasparov
