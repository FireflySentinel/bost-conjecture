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

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem exists_moved_section (g : G) (P : FiniteAffineStage H) (x : stageCore P) :
    ∃ y : StageDeformation (finiteAffineMove A g P),
      deformationStageZero (finiteAffineDim H (finiteAffineMove A g P)) y=
        stageOfAffineIso (finiteAffineMoveChart A g P)
          (deformationStageZero (finiteAffineDim H P) x.val) ∧
      ∀ (a : Time) (s : ℝ) (ψ : Fock (RealVec (finiteAffineDim H P))),
        stagePositiveOperator a y s
          (Schrodinger.schrodingerAt (finiteAffineDim H (finiteAffineMove A g P)) a a.property.1
            (normalUnitary A g P (positiveTime a) ψ))=
        Schrodinger.schrodingerAt (finiteAffineDim H (finiteAffineMove A g P)) a a.property.1
          (normalUnitary A g P (positiveTime a)
            ((Schrodinger.schrodingerAt (finiteAffineDim H P) a a.property.1).symm
              (stagePositiveOperator a x.val s
                (Schrodinger.schrodingerAt (finiteAffineDim H P) a a.property.1 ψ)))) :=
  exists_transportSection (finiteAffineMoveChart A g P) x.val

end Bost.Amenable.HigsonKasparov
