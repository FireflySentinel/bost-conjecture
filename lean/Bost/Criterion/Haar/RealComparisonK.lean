module

public import Bost.Criterion.Haar.RealReducedComplexification
public import Bost.KK.Complexify.ClassMap

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic KK LocallyCompact Statement

universe u v

attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

section Scalars

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def regularReducedComparisonK (D : GAlgebra.{u} 𝕜 G) [D.action.StronglyContinuous]
    [D.action.PreservesStar] (j : ℤ) :=
  nonUnitalKComparisonMap (toReduced μ D).toNonUnitalAlgHom (continuous_toReduced μ D) j

end Scalars

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule
  GAlgebra.scalarTower GAlgebra.smulCommClass

theorem realReducedComparisonK_bijective_of_complex (X : Obj.{u} ℝ G)
    (h : ∀ j, Function.Bijective (universalRegularHaarComparisonK (Complexify.obj X).alg.action μ j))
    (j : ℤ) : Function.Bijective (regularReducedComparisonK μ X.alg j) := by
  let P := fun D : GAlgebra.{u} ℝ G =>
    ∀ [D.action.StronglyContinuous] [D.action.PreservesStar], Function.Bijective (regularReducedComparisonK μ D j)
  have hp : P (realAlgebra X.alg.carrier X.alg.action) := by
    intro _ _
    have hb := realReducedKComparison_bijective X.alg.action μ (Complexify.form X) (Complexify.compat X) h j
    exact hb
  have ht := @Eq.mp (P (realAlgebra X.alg.carrier X.alg.action)) (P X.alg)
    (congrArg P (realAlgebra_eq X.alg)) (@hp)
  have hC := X.continuous
  have hS := X.admissible.1
  exact @ht hC hS

end Bost.Criterion.Haar
