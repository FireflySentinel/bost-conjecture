module

public import Bost.Criterion.Haar.RealificationAssemblyComparison

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty

namespace Bost.Criterion.Haar

open KK KK.Existence Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

attribute [local instance] Top.group realifyActionContinuous

variable [BottData ℝ] [NeZero (BottData.d ℝ)] [NeZero (BottData.c ℝ)]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

omit [BottData ℝ] [NeZero (BottData.d ℝ)]
    [NeZero (BottData.c ℝ)] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] in
private theorem liftK_id {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NeZero (BottData.c 𝕜)] (X : Obj.{u} 𝕜 G) :
    liftK μ 0 (𝟙 X) = AddMonoidHom.id _ := by
  have hi : Continuous (NonUnitalAlgHom.id 𝕜 (GAlgebra.Crossed μ X.alg)) := continuous_id
  rw [← ofHom_id, liftK_ofHom]
  exact (nonUnitalKComparisonMap_congr 0 (crossed_id μ X) (continuous_crossed μ _) hi).trans
    (nonUnitalKComparisonMap_id 0 hi)

def liftKFunctor (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NeZero (BottData.c 𝕜)] : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{max u v} where
  obj X := AddCommGrpCat.of (NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ X.alg) 0)
  map a := AddCommGrpCat.ofHom (liftK μ 0 a)
  map_id X := by
    rw [liftK_id]
    rfl
  map_comp a b := by
    rw [liftK_comp]
    rfl

def realifyClassFunctor : Obj.{u} ℂ G ⥤ Obj.{u} ℝ G where
  obj A := Realify.obj A
  map a := Realify.classMap a
  map_id A := Realify.classMap_id A
  map_comp a b := Realify.classMap_comp a b

end Bost.Criterion.Haar
