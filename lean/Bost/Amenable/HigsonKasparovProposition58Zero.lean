module

public import Bost.Amenable.HigsonKasparovProposition58

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

theorem apply_eq_of_eq {B : Type*} (act : B → B) {u u' v v' : B} (h₁ : u=u') (h₂ : v=v')
    (h : act u'=v') : act u=v := by
  subst h₁ h₂
  exact h

theorem hilbertAlgebraAction_move {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : Type*} [Group G] {A : AffineData H G} (g : G) (P : FiniteAffineStage H)
    (f : finiteAffineAlg P)
    (f' : finiteAffineAlg (finiteAffineMove A g P))
    (hf : f'=stageOfAffineIso (finiteAffineMoveChart A g P) f) :
    hilbertAlgebraAction A g (hilbertStageInclude H P f)=
      hilbertStageInclude H (finiteAffineMove A g P) f' := by
  rw [hilbertAlgebraAction_stage,hf]
  rfl

theorem move_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Type*} [Group G] {h : CompactWeight H}
    {A : AffineData H G} (g : G) (P : FiniteAffineStage H) (x : stageCore P)
    (y : stageCore (finiteAffineMove A g P))
    (hz : deformationStageZero (finiteAffineDim H (finiteAffineMove A g P)) y.val=
      stageOfAffineIso (finiteAffineMoveChart A g P)
        (deformationStageZero (finiteAffineDim H P) x.val)) :
    hilbertAlgebraAction A g (basicSection h P x).1=
      (basicSection h (finiteAffineMove A g P) y).1 :=
  apply_eq_of_eq (fun b : HilbertAlgebra H => hilbertAlgebraAction A g b)
    (basicSection_zero h P x) (basicSection_zero h (finiteAffineMove A g P) y)
    (hilbertAlgebraAction_move g P _ _ hz)

end Bost.Amenable.HigsonKasparov
