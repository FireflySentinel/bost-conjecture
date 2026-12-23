module

public import Bost.Criterion.Gamma.PointClass
public import Bost.Criterion.Gamma.InducedComparison

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact TopSide Criterion.Haar Criterion.Gamma

universe u v

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

theorem comparison_point_map {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [BottData ℂ]
    [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
    (Z : CocompactSubspace G S) (c : Cutoff μ Z) (E : Obj.{max u v} ℂ G)
    (f : EquivHom (spaceObj.{max u v, v} ℂ Z) E)
    (hgu : universalRegularHaarComparison E.alg.action μ
          (crossed μ f (c.projection ℂ (-1/2))) *
        universalRegularHaarComparison E.alg.action μ
          (crossed μ f (c.projection ℂ (-1/2))) =
      universalRegularHaarComparison E.alg.action μ (crossed μ f (c.projection ℂ (-1/2)))) :
    (reducedLift.{max u v, v} μ 0).map (ofHom f)
        ((reducedComparisonNat.{max u v, v} μ 0).app (spaceObj.{max u v, v} ℂ Z)
          (point.{max u v, v} μ ℂ Z)) =
      (idealIdempotentKZero (𝕜 := ℂ)
        (universalRegularHaarComparison E.alg.action μ (crossed μ f (c.projection ℂ (-1/2))))
        hgu : (reducedLift.{max u v, v} μ 0).obj E) := by
  have hpp : c.projection ℂ (-1/2) * c.projection ℂ (-1/2) = c.projection ℂ (-1/2) :=
    c.projection_idempotent ℂ (-1/2)
  have hpZ : universalRegularHaarComparison (spaceObj.{max u v, v} ℂ Z).alg.action μ
        (c.projection ℂ (-1/2)) *
      universalRegularHaarComparison (spaceObj.{max u v, v} ℂ Z).alg.action μ
        (c.projection ℂ (-1/2)) =
      universalRegularHaarComparison (spaceObj.{max u v, v} ℂ Z).alg.action μ
        (c.projection ℂ (-1/2)) :=
    (map_mul (universalRegularHaarComparison (spaceObj.{max u v, v} ℂ Z).alg.action μ)
      (c.projection ℂ (-1/2)) (c.projection ℂ (-1/2))).symm.trans
      (congrArg (universalRegularHaarComparison (spaceObj.{max u v, v} ℂ Z).alg.action μ) hpp)
  have hZ := reducedComparison_point.{max u v, v} μ Z c _ hpZ rfl
  have hfp := reducedCrossed_comparison.{u,v} μ (spaceObj.{max u v, v} ℂ Z) E f
    (c.projection ℂ (-1/2))
  have hR := reducedLift_map_idempotent.{max u v, v} μ f _ hpZ _ hgu hfp
  exact (congrArg (fun y => (reducedLift.{max u v, v} μ 0).map (ofHom f) y) hZ).trans hR

end Bost.Simplicial
