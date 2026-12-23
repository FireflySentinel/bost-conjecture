module

public import Bost.Criterion.Haar.GreenTrivialK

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
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

theorem trivialCrossed_K_bijective (f : A →⋆ₙₐ[ℂ] B) [IsIso (ofHom (trivialHom f))] :
    Bijective (nonUnitalKComparisonMap
      (crossed (Measure.count : Measure PUnit.{1}) (trivialHom f))
      (continuous_crossed (Measure.count : Measure PUnit.{1}) (trivialHom f)) 0) := by
  have hlift : IsIso ((lift.{w, 0} (𝕜 := ℂ) (Measure.count : Measure PUnit.{1}) 0).map
      (ofHom (trivialHom f))) := inferInstance
  rw [lift_hom] at hlift
  exact (ConcreteCategory.isIso_iff_bijective _).mp hlift

end Bost.Criterion.Haar.Green
