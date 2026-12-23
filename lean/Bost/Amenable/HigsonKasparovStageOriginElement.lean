module

public import Bost.Amenable.HigsonKasparovStageOrigin
public import Bost.Amenable.HigsonKasparovTensorVacuum

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap InnerProductSpace
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField Bost.Analytic

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem dim_originStage : finiteAffineDim H (affineOriginStage H) = 0 := pointStage_dim 0

def originElement : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] StageDeformation (affineOriginStage H) :=
  originLift dim_originStage

omit [CompleteSpace H] in
theorem stagePositive_originElement (a : Time) (g : C₀(ℝ, ℂ)) :
    stagePositive (affineOriginStage H) a (originElement g) =
      scalarCoefficientSection g (1 : SpinSpace (affineOriginStage H) →L[ℂ]
        SpinSpace (affineOriginStage H)) :=
  deformationStagePositive_originLift dim_originStage a g

omit [CompleteSpace H] in
theorem zeroSectionHom_originLift (P : FiniteAffineStage H) (hm : finiteAffineDim H P = 0)
    (g : C₀(ℝ, ℂ)) :
    zeroSectionHom P (originLift hm g) = hilbertStageInclude H P (bottFunction g) :=
  congrArg (hilbertStageInclude H P) (deformationStageZero_originLift hm g)

omit [CompleteSpace H] in
theorem zeroSectionHom_originElement (g : C₀(ℝ, ℂ)) :
    zeroSectionHom (affineOriginStage H) (originElement g) =
      dualDiracMorphism H ⟨1, le_refl (1 : ℝ)⟩ g := by
  have h₁ : dilation ⟨1, le_refl (1 : ℝ)⟩ g = g := ZeroAtInftyContinuousMap.ext fun x => by
    rw [dilation_apply]
    exact congrArg g (by rw [inv_one, one_mul])
  have h₂ : dualDiracMorphism H ⟨1, le_refl (1 : ℝ)⟩ g =
      hilbertStageInclude H (affineOriginStage H) (bottFunction g) :=
    (dualDiracMorphism_apply H _ g).trans (congrArg (fun f : C₀(ℝ, ℂ) =>
      hilbertStageInclude H (affineOriginStage H) (bottFunction f)) h₁)
  exact (zeroSectionHom_originLift (affineOriginStage H) dim_originStage g).trans h₂.symm

omit [CompleteSpace H] in
theorem stageUnitary_vacuum (a : Ioi (0 : ℝ)) :
    stageUnitary (affineOriginStage H) a
      (TensorHilbert.pure (FockSpace.vacuum (H := (affineOriginStage H).val.directionᗮ))
        (FockSpace.vacuum (H := RealVec (finiteAffineDim H (affineOriginStage H))))) =
      FockSpace.vacuum := by
  have hs : stageShift (affineOriginStage H) a = 0 := by
    rw [stageShift, affineOriginStage_origin, smul_zero]
  change translation (stageShift (affineOriginStage H) a)
    (secondQuantizationEquiv (stageSplitting (affineOriginStage H)).symm
      (split.symm (twist _ _ (TensorHilbert.pure FockSpace.vacuum FockSpace.vacuum)))) =
    FockSpace.vacuum
  have h₁ : (split.symm (TensorHilbert.pure
      (FockSpace.vacuum (H := (affineOriginStage H).val.directionᗮ))
      (FockSpace.vacuum (H := RealVec (finiteAffineDim H (affineOriginStage H)))))) =
      FockSpace.vacuum := by
    rw [← split_vacuum, LinearIsometryEquiv.symm_apply_apply]
  have h₂ : secondQuantizationEquiv (stageSplitting (affineOriginStage H)).symm
      (FockSpace.vacuum (H := WithLp 2 ((affineOriginStage H).val.directionᗮ ×
        RealVec (finiteAffineDim H (affineOriginStage H))))) = FockSpace.vacuum := by
    rw [FockSpace.vacuum, secondQuantizationEquiv_monomial, FockSpace.vacuum]
    congr 1 <;> funext i <;> exact i.elim0
  rw [twist_pure_vacuum, h₁, h₂, hs]
  exact translationIsometry_zero _

end Bost.Amenable.HigsonKasparov
