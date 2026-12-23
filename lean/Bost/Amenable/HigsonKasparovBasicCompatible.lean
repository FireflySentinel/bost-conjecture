module

public import Bost.Amenable.HigsonKasparovBasicReduction
public import Bost.Amenable.HigsonKasparovBasicFamily
public import Bost.Amenable.HigsonKasparovBasicLimit
public import Bost.Amenable.HigsonKasparovBasicTransported
public import Bost.Amenable.HigsonKasparovBasicTransportedExists
public import Bost.Amenable.HigsonKasparovBasicCore

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open FockSpace TensorHilbert Deformation ContinuousField Bost.Analytic

attribute [local irreducible] finiteAffineDim finiteAffineComplementDim

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

theorem fiberHom_eq_stageEmbedding {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] (h : CompactWeight H) (P : FiniteAffineStage H)
    (a : Time) (x : StageDeformation P) :
    fiberHom h P a x=stageEmbedding h P (positiveTime a) (stagePositive P a x) := rfl

theorem sub_mem_nullSections_of {A C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra C]
    {z w : Sections A C} (h₁ : z.1=w.1)
    (h₂ : Tendsto (fun t => ‖z.2 t-w.2 t‖) zeroFilter (𝓝 0)) (h₃ : z.2 endTime=w.2 endTime) :
    z-w ∈ nullSections A C :=
  mem_nullSections.mpr ⟨sub_eq_zero.mpr h₁,tendsto_zero_iff_norm_tendsto_zero.mpr h₂,
    sub_eq_zero.mpr h₃⟩

theorem exists_basic_elementary.{u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] (h : CompactWeight H)
    (P Q : FiniteAffineStage H) (hPQ : P ≤ Q)
    (hQ : (Q.val : Set H) ⊆ h.domain) (g : C₀(ℝ,ℂ)) (M : endKernel (finiteAffineDim H P)) :
    ∃ y : stageCore Q,basicSection h Q y-
      basicSection h P (endInclusion P (scalarCoefficientSection g M)) ∈
        nullSections _ _ := by
  have hVW : P.val.direction ≤ Q.val.direction := AffineSubspace.direction_le hPQ
  have hW := complement_le_domain h P Q hQ
  have hMend (i j : StageMatrixIndex (finiteAffineDim H P)) :
      evaluationTime endTime (M.val i j)=0 :=
    congrArg (fun T => T i j) (closedKernel_val _ M)
  have hzc : ∀ t i j,(endInclusion P (scalarCoefficientSection g M)).val t i j=g t • M.val i j :=
    fun _ _ _ => rfl
  refine (exists_transported P Q hPQ g M.val
    (endInclusion P (scalarCoefficientSection g M)).val hzc).elim fun y hy => ?_
  have hcore : y ∈ stageCore Q := mem_stageCore_of_block_formula P Q hPQ g M.val y hy.2 hMend
  refine ⟨⟨y,hcore⟩,sub_mem_nullSections_of ?_ ?_ ?_⟩
  · exact (basicSection_zero h Q ⟨y,hcore⟩).trans
      (((congrArg (hilbertStageInclude H Q) hy.1).trans (hilbertStageInclude_map H P Q hPQ _)).trans
        (basicSection_zero h P (endInclusion P (scalarCoefficientSection g M))).symm)
  · have hb (a : Time) : (stageSplitting Q).symm (WithLp.toLp 2
        (0,(Real.sqrt a.val)⁻¹ • adaptedToStandardCoordinates P Q hPQ 0))+
        stageShift Q (positiveTime a)=stageShift P (positiveTime a) :=
      stageShift_block P Q hPQ (positiveTime a)
    have ht := tendsto_stageEmbedding_compare h P Q hVW hW (complementCoordinates P Q)
      (blockCoordinates P Q hPQ) g
      (fun a => (Real.sqrt a.val)⁻¹ • adaptedToStandardCoordinates P Q hPQ 0) hb
      (stageSplitting_block P Q hPQ hVW) (fun a => stagePositive Q a y)
      (fun a => matrixAtTime a M.val) _ (norm_matrixAtTime_le P M.val) hy.2
    exact ht.congr fun a => congrArg₂ (fun u v => ‖u-v‖)
      ((basicSection_positive h Q ⟨y,hcore⟩ a).trans (fiberHom_eq_stageEmbedding h Q a y)).symm
      ((basicSection_positive h P (endInclusion P (scalarCoefficientSection g M)) a).trans
        ((fiberHom_eq_stageEmbedding h P a _).trans
          (congrArg (stageEmbedding h P (positiveTime a))
            (stagePositive_of_scalar P a g M.val
              (endInclusion P (scalarCoefficientSection g M)).val hzc)))).symm
  · exact (basicSection_end_zero h Q ⟨y,hcore⟩).trans
      (basicSection_end_zero h P (endInclusion P (scalarCoefficientSection g M))).symm

theorem basicCompatible.{u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] (h : CompactWeight H) : BasicCompatible h :=
  fun P Q hPQ hQ x =>
    exists_basic_of_elementary h P Q (exists_basic_elementary h P Q hPQ hQ) x

end Bost.Amenable.HigsonKasparov
