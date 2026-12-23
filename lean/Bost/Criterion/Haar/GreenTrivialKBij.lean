module

public import Bost.Criterion.Haar.GreenTrivialKSingle
public import Bost.Criterion.Haar.GreenTrivialKLift
public import Bost.Criterion.Haar.GreenIdempotentPath

@[expose] public noncomputable section

attribute [local irreducible] HomotopyGroup.commGroup

open CategoryTheory MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function
  TopologicalSpace
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace CStarAlgebra
  Topology ZeroAtInfty

namespace Bost.Criterion.Haar.Green

open LocallyCompact Analytic KK Statement

universe u v w

variable {A : Type w} [NonUnitalCStarAlgebra A] [SeparableSpace A]
  {B : Type w} [NonUnitalCStarAlgebra B] [SeparableSpace B]

variable [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

theorem K_bijective_of_isIso (f : A →⋆ₙₐ[ℂ] B) [IsIso (ofHom (trivialHom f))] :
    Bijective (nonUnitalKComparisonMap (𝕜 := ℂ) (E := A) (R := B) f.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom f) 0) := by
  have hcrossed := trivialCrossed_K_bijective f
  have hsquare : (crossed (Measure.count : Measure PUnit.{1}) (trivialHom f)).comp
      (singleHom (A := A)) = (singleHom (A := B)).comp f.toNonUnitalAlgHom := by
    refine NonUnitalAlgHom.ext fun a => trivialCrossed_ext ?_
    have h := ae_count_iff.mp (HaarCrossedProduct.coe_mapCoefficients
      (μ := (Measure.count : Measure PUnit.{1})) (trivialHom f).toHom.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom f) (trivialHom f).equivariant (singleElement a)) PUnit.unit
    refine h.trans (Eq.trans ?_ (crossedValue_single (A := B) (f a)).symm)
    exact congrArg f (crossedValue_single a)
  have he : (evaluationHom (A := B)).comp
      ((crossed (Measure.count : Measure PUnit.{1}) (trivialHom f)).comp (singleHom (A := A))) =
      f.toNonUnitalAlgHom := by
    rw [hsquare]
    exact NonUnitalAlgHom.ext fun a => crossedValue_single (f a)
  exact K_bijective_of_factorization f.toNonUnitalAlgHom (singleHom (A := A))
    (crossed (Measure.count : Measure PUnit.{1}) (trivialHom f)) (evaluationHom (A := B))
    (continuous_nonUnitalCStarHom f) (continuous_singleHom A)
    (continuous_crossed (Measure.count : Measure PUnit.{1}) (trivialHom f))
    (continuous_evaluationHom B) he 0 (singleHom_K_bijective A) hcrossed
    (evaluationHom_K_bijective B)

end Bost.Criterion.Haar.Green
