module

public import Bost.Amenable.HigsonKasparovProposition58Limit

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

theorem tendsto_movedSpectral (hA : h.Adapted A) (g : G) (P : FiniteAffineStage H)
    (y : StageDeformation (finiteAffineMove A g P)) :
    Tendsto (fun a : Time => ‖movedSpectral hA g P a
        (stagePositive (finiteAffineMove A g P) a y)-
      stageSpectral h (finiteAffineMove A g P) (positiveTime a)
        (stagePositive (finiteAffineMove A g P) a y)‖) zeroFilter (𝓝 0) := by
  have h₁ := tendsto_spectralField_sub (α:=Time)
    (M:=CStarMatrix (StageMatrixIndex (finiteAffineDim H (finiteAffineMove A g P)))
      (StageMatrixIndex (finiteAffineDim H (finiteAffineMove A g P)))
      (DeformationAlgebra (RealVec (finiteAffineDim H (finiteAffineMove A g P)))))
    (fun a => spinRep (finiteAffineMove A g P) (positiveTime a)) (fun a => movedField hA g P a)
    (fun a => (normalData h (finiteAffineMove A g P) (positiveTime a)).oddTransform.fieldHom)
    (fun a => movedEigenBasis A g h P a)
    (fun a s => (normalData h (finiteAffineMove A g P) (positiveTime a)).eigenBasis s)
    (fun a s => (normalData h P (positiveTime a)).eigenValue s)
    (fun a s => (normalData h (finiteAffineMove A g P) (positiveTime a)).eigenValue s)
    (fun a => movedField_eigen hA g P a)
    (fun a s g' j => (normalData h (finiteAffineMove A g P) (positiveTime a)).fieldHom_eigenBasis
      s g' j)
    (tendsto_movedField hA g P) (fun a => stagePositive (finiteAffineMove A g P) a)
    (matrixPositiveHom (finiteAffineMove A g P))
    (stagePositive_coefficient (finiteAffineMove A g P)) y
  exact h₁

end Bost.Amenable.HigsonKasparov
