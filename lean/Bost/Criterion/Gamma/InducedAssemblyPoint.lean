module

public import Bost.Criterion.Gamma.PointClass
public import Bost.Criterion.Haar.GreenEquivSubClassEq

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact TopSide Criterion.Haar Criterion.Gamma

universe u v

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

theorem point_eq_reducedIdemClass {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ] [SecondCountableTopology Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] (ρ : Measure Γ) [IsHaarMeasure ρ] [InnerRegular ρ]
    [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction Γ S] [ContinuousSMul Γ S] [ProperSMul Γ S]
    (Y : CocompactSubspace Γ S) (c : Cutoff ρ Y)
    (hq : universalRegularHaarComparison (spaceObj.{max u v, v} ℂ Y).alg.action ρ
          (c.projection ℂ (-1/2)) *
        universalRegularHaarComparison (spaceObj.{max u v, v} ℂ Y).alg.action ρ
          (c.projection ℂ (-1/2)) =
      universalRegularHaarComparison (spaceObj.{max u v, v} ℂ Y).alg.action ρ
        (c.projection ℂ (-1/2))) :
    (reducedComparisonNat.{max u v, v} ρ 0).app (spaceObj.{max u v, v} ℂ Y)
        (point.{max u v, v} ρ ℂ Y) =
      Bost.Criterion.Haar.Green.reducedIdemClass.{max u v, v} ρ (spaceObj.{max u v, v} ℂ Y)
        (universalRegularHaarComparison (spaceObj.{max u v, v} ℂ Y).alg.action ρ
          (c.projection ℂ (-1/2))) hq :=
  (reducedComparison_point.{max u v, v} ρ Y c _ hq rfl).trans
    (Bost.Criterion.Haar.Green.reducedIdemClass_eq.{max u v, v} ρ (spaceObj.{max u v, v} ℂ Y)
      _ hq).symm

end Bost.Simplicial
