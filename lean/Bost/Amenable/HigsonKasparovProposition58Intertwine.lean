module

public import Bost.Amenable.HigsonKasparovProposition58Spectral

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

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem spinRep_stagePositive (P : FiniteAffineStage H) (a : Time) (x : StageDeformation P)
    (s : ℝ) (v : StageFiber P) :
    spinRep P (positiveTime a) (stagePositive P a x s) v=
      (Schrodinger.schrodingerAt (finiteAffineDim H P) a a.property.1).symm
        (stagePositiveOperator a x s
          (Schrodinger.schrodingerAt (finiteAffineDim H P) a a.property.1 v)) := rfl

omit [TopologicalSpace.SeparableSpace H] in
theorem movedSpectral_intertwines (hA : h.Adapted A) (g : G) (P : FiniteAffineStage H)
    (x : StageDeformation P) (x' : StageDeformation (finiteAffineMove A g P)) (a : Time) (s : ℝ)
    (hrel : ∀ (s : ℝ) (ψ : Fock (RealVec (finiteAffineDim H P))),
      stagePositiveOperator a x' s
          (Schrodinger.schrodingerAt (finiteAffineDim H (finiteAffineMove A g P)) a a.property.1
            (normalUnitary A g P (positiveTime a) ψ))=
        Schrodinger.schrodingerAt (finiteAffineDim H (finiteAffineMove A g P)) a a.property.1
          (normalUnitary A g P (positiveTime a)
            ((Schrodinger.schrodingerAt (finiteAffineDim H P) a a.property.1).symm
              (stagePositiveOperator a x s
                (Schrodinger.schrodingerAt (finiteAffineDim H P) a a.property.1 ψ)))))
    (y : TensorFock P.val.directionᗮ (RealVec (finiteAffineDim H P))) :
    movedSpectral hA g P a (stagePositive (finiteAffineMove A g P) a x') s
        (stageMoveUnitary A g P (positiveTime a) y)=
      stageMoveUnitary A g P (positiveTime a)
        (stageSpectral h P (positiveTime a) (stagePositive P a x) s y) := by
  have hρ (s' : ℝ) (v : Fock (RealVec (finiteAffineDim H P))) :
      spinRep (finiteAffineMove A g P) (positiveTime a)
          (stagePositive (finiteAffineMove A g P) a x' s')
          (normalUnitary A g P (positiveTime a) v)=
        normalUnitary A g P (positiveTime a)
          (spinRep P (positiveTime a) (stagePositive P a x s') v) := by
    refine (spinRep_stagePositive _ a x' s' _).trans ?_
    refine (congrArg (Schrodinger.schrodingerAt (finiteAffineDim H (finiteAffineMove A g P))
      a a.property.1).symm (hrel s' v)).trans ?_
    refine (LinearIsometryEquiv.symm_apply_apply _ _).trans ?_
    exact congrArg (normalUnitary A g P (positiveTime a))
      (spinRep_stagePositive P a x s' v).symm
  exact spectralOp_tensorCongr (secondQuantizationEquiv (normalIsometry A g P))
    (normalUnitary A g P (positiveTime a)) ((normalData h P (positiveTime a)).eigenBasis s)
    (movedEigenBasis A g h P a s) (movedEigenBasis_apply g P a s) (spinRep P (positiveTime a))
    (spinRep (finiteAffineMove A g P) (positiveTime a))
    ((normalData h P (positiveTime a)).eigenValue s)
    (stagePositive P a x) (stagePositive (finiteAffineMove A g P) a x') hρ y

end Bost.Amenable.HigsonKasparov
