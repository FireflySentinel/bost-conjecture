module

public import Bost.Amenable.HigsonKasparovBasicLimit
public import Bost.Amenable.HigsonKasparovBasicSection
public import Bost.Amenable.HigsonKasparovBasicTransported
public import Bost.Amenable.HigsonKasparovBasicGeometry
public import Bost.Amenable.HigsonKasparovStageProductLimit
public import Bost.Amenable.HigsonKasparovBottLift

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open FockSpace TensorHilbert Deformation ContinuousField Bost.Analytic

attribute [local irreducible] finiteAffineDim finiteAffineComplementDim

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

theorem zeroSectionHom_eq_of_transport.{u} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P Q : FiniteAffineStage H) (hPQ : P ≤ Q) (g : C₀(ℝ,ℂ))
    (M : CStarMatrix (StageMatrixIndex (finiteAffineDim H P))
      (StageMatrixIndex (finiteAffineDim H P))
      (DeformationAlgebra (RealVec (finiteAffineDim H P))))
    (x : StageDeformation P) (hx : ∀ t i j,x t i j=g t • M i j) (y : StageDeformation Q)
    (hy : deformationStageZero (finiteAffineDim H Q) y=
      stageOfAffineIso (adaptedToStandardCoordinates P Q hPQ)
        (deformationStageZero (finiteAffineDim H P+finiteAffineComplementDim H P Q)
          (stageProduct M (bottLift (finiteAffineComplementDim H P Q) g)))) :
    zeroSectionHom Q y=zeroSectionHom P x := by
  have h₁ := deformationStageZero_stageProduct g M x hx
    (bottLift (finiteAffineComplementDim H P Q) g) (deformationStageZero_bottLift g)
  have h₂ : stageZero Q y=finiteAffineTransition hPQ (stageZero P x) :=
    hy.trans (congrArg (stageOfAffineIso (adaptedToStandardCoordinates P Q hPQ)) h₁)
  exact (congrArg (hilbertStageInclude H Q) h₂).trans
    (hilbertStageInclude_map H P Q hPQ (stageZero P x))

theorem basicSection_sub_mem_nullSections.{u} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] (h : CompactWeight H)
    (P Q : FiniteAffineStage H) (hVW : P.val.direction ≤ Q.val.direction)
    (hW : P.val.directionᗮ ⊓ Q.val.direction ≤ h.domain) {n : ℕ}
    (U : RealVec n ≃ₗᵢ[ℝ] ↥(P.val.directionᗮ ⊓ Q.val.direction))
    (ec : WithLp 2 (RealVec (finiteAffineDim H P) × RealVec n) ≃ₗᵢ[ℝ]
      RealVec (finiteAffineDim H Q))
    (be : Time → RealVec (finiteAffineDim H Q))
    (hb : ∀ a,(stageSplitting Q).symm (WithLp.toLp 2 (0,be a))+stageShift Q (positiveTime a)=
      stageShift P (positiveTime a))
    (hL : ∀ (u : Q.val.directionᗮ) (v : RealVec (finiteAffineDim H P)) (d : RealVec n),
      (stageSplitting Q).symm (WithLp.toLp 2 (u,ec (WithLp.toLp 2 (v,d))))=
        (stageSplitting P).symm (WithLp.toLp 2 (CompactWeight.sumSplitting P.val.direction
          Q.val.direction hVW U (WithLp.toLp 2 (u,d)),v)))
    (g : C₀(ℝ,ℂ))
    (M : CStarMatrix (StageMatrixIndex (finiteAffineDim H P))
      (StageMatrixIndex (finiteAffineDim H P))
      (DeformationAlgebra (RealVec (finiteAffineDim H P))))
    (x : stageCore P) (y : stageCore Q) (hzero : zeroSectionHom Q y.val=zeroSectionHom P x.val)
    (hz : ∀ (a : Time) (t : ℝ),spinRep Q (positiveTime a) (stagePositive Q a y.val t)=
      (blockIsometry ec (be a)).conjStarAlgEquiv
        (tensorOp (spinRep P (positiveTime a) (matrixAtTime a M))
          ((stageDirac n a.val).oddTransform.fieldHom g t)))
    (hP : ∀ a : Time,stagePositive P a x.val=
      scalarCoefficientSection (𝕜:=ℂ) g (matrixAtTime a M)) :
    basicSection h Q y-basicSection h P x ∈ nullSections _ _ := by
  refine ⟨?_,?_,?_⟩
  · exact sub_eq_zero.mpr ((basicSection_zero h Q y).trans
      (hzero.trans (basicSection_zero h P x).symm))
  · have ht := tendsto_stageEmbedding_compare h P Q hVW hW U ec g be hb hL
      (fun a => stagePositive Q a y.val) (fun a => matrixAtTime a M) _
      (norm_matrixAtTime_le P M) hz
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (ht.congr fun a => ?_)
    have h₁ : (basicSection h Q y).2 a=
        stageEmbedding h Q (positiveTime a) (stagePositive Q a y.val) :=
      basicSection_positive h Q y a
    have h₂ : (basicSection h P x).2 a=stageEmbedding h P (positiveTime a)
        (scalarCoefficientSection (𝕜:=ℂ) g (matrixAtTime a M)) :=
      (basicSection_positive h P x a).trans
        (congrArg (stageEmbedding h P (positiveTime a)) (hP a))
    exact congrArg norm (congrArg₂ (·-·) h₁ h₂).symm
  · exact sub_eq_zero.mpr ((basicSection_end_zero h Q y).trans (basicSection_end_zero h P x).symm)

end Bost.Amenable.HigsonKasparov
