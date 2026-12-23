module

public import Bost.Amenable.HigsonKasparovBasicSectionLimit
public import Bost.Amenable.HigsonKasparovStageCutoff
public import Bost.Amenable.HigsonKasparovStageDensity

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation ContinuousField

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder complexOrder complexStarOrder
  suspendedSymbolOrder suspendedSymbolStarOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H)

omit [TopologicalSpace.SeparableSpace H] in
theorem dense_compactWeight_domain : Dense (h.domain : Set H) := by
  have h₁ : h.domain.topologicalClosure=⊤ := by
    refine Submodule.orthogonal_eq_bot_iff.mp ?_
    rw [Submodule.orthogonal_closure]
    refine (Submodule.eq_bot_iff _).mpr fun x hx => h.injective ?_
    have h₂ : h.resolvent x=0 := by
      refine inner_self_eq_zero (𝕜:=ℝ).mp ?_
      rw [h.symmetric]
      exact (Submodule.mem_orthogonal' _ _).mp hx _ ⟨_,rfl⟩
    rw [h₂,map_zero]
  exact (Submodule.dense_iff_topologicalClosure_eq_top).mpr h₁

abbrev DomainStage := {P : FiniteAffineStage H // (P.val : Set H) ⊆ h.domain}

instance : Nonempty (DomainStage h) := by
  refine ⟨⟨⟨({0} : AffineSubspace ℝ H),⟨⟨⟨0,by simp⟩⟩,inferInstance⟩⟩,fun x hx => ?_⟩⟩
  change x ∈ ({0} : AffineSubspace ℝ H) at hx
  rw [AffineSubspace.mem_singleton_iff] at hx
  rw [hx]
  exact h.domain.zero_mem

instance : IsDirectedOrder (DomainStage h) where
  directed P Q := by
    have hP : P.val.val ≤ P.val.val ⊔ Q.val.val := le_sup_left
    have hQ : Q.val.val ≤ P.val.val ⊔ Q.val.val := le_sup_right
    let R : FiniteAffineStage H := ⟨P.val.val ⊔ Q.val.val,⟨
      ⟨⟨(Classical.arbitrary P.val.val : H),hP (Classical.arbitrary P.val.val).property⟩⟩,
      inferInstance⟩⟩
    have hR : R.val ≤ h.domain.toAffineSubspace := sup_le P.property Q.property
    exact ⟨⟨R,hR⟩,hP,hQ⟩

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem stageZero_cutSuspended (P : FiniteAffineStage H) (x : StageDeformation P) :
    stageZero P (cutSuspended (E:=RealVec (finiteAffineDim H P))
      (I:=StageMatrixIndex (finiteAffineDim H P)) x)=stageZero P x :=
  suspendedMatrixPoint_eq_of_eq (evaluationZero (E:=RealVec (finiteAffineDim H P)))
    (spinOperatorEquiv (finiteAffineDim H P)).toNonUnitalStarAlgHom
    (spinOperatorEquiv (finiteAffineDim H P)).injective
    (deformationStageCoordinates (finiteAffineDim H P)) _ x
    (suspendedMatrixEvaluateZero_cutSuspended (E:=RealVec (finiteAffineDim H P))
      (I:=StageMatrixIndex (finiteAffineDim H P)) x)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem surjective_stageZero (P : FiniteAffineStage H) : Function.Surjective (stageZero P) :=
  deformationStageZero_surjective (finiteAffineDim H P)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem exists_stageCore_preimage (P : FiniteAffineStage H) (f : finiteAffineAlg P) :
    ∃ x : stageCore P,stageZero P x.val=f :=
  exists_lift_of_invariant (stageZero P) (surjective_stageZero P) (stageCore P)
    (cutSuspended (E:=RealVec (finiteAffineDim H P)) (I:=StageMatrixIndex (finiteAffineDim H P)))
    (suspendedMatrixEvaluateAt_cutSuspended (E:=RealVec (finiteAffineDim H P))
      (I:=StageMatrixIndex (finiteAffineDim H P))) (stageZero_cutSuspended P) f

end Bost.Amenable.HigsonKasparov
