module

public import Bost.Criterion.Gamma.CornerPoint
public import Bost.Criterion.Gamma.Descent
public import Bost.Criterion.Gamma.ReducedCast

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External KK.Orbit KK.ScalarIndex Haar Criterion.Haar
  TopSide

universe u v

set_option allowUnsafeReducibility true

attribute [local irreducible] HomotopyGroup.commGroup OAI.WeakPureInfiniteness.spatialAmbientCStar
  Bost.Analytic.NonUnitalK Bost.Analytic.nonUnitalKComparisonMap
  Bost.LocallyCompact.faithfulCoefficientHilbert Bost.LocallyCompact.faithfulCoefficientRepresentation

attribute [-instance] Complex.instNormedField Complex.instDenselyNormedField

attribute [local instance] cornerPointOrder cornerPointStarOrder cornerPointCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S)

theorem map_reducedClass_point (c : Cutoff μ Y) (z : (reducedLift.{max u v,v} μ 0).obj D) :
    (reducedLift.{max u v,v} μ 0).map ((rightUnit (spaceObj ℂ Y)).inv ≫
        tensorMor (reducedClass.{u,v} μ D z) (spaceObj ℂ Y))
        ((reducedComparisonNat.{max u v,v} μ 0).app (spaceObj ℂ Y) (point μ ℂ Y)) =
      pointK.{max u v,v} μ (spaceObj ℂ Y) (c.projection ℂ (-1/2)) (c.projection_idempotent ℂ _)
        (c.projection_selfAdjoint ℂ) (reducedTrivialObj μ ScalarIndex.singletonGroup D)
        (reducedTrivialK μ D z) := by
  have homega : ScalarIndex.omega (reducedTrivialObj μ ScalarIndex.singletonGroup D)
      (reducedScalarEquiv μ D (ScalarIndex.omega_bijective _) z) = reducedTrivialK μ D z :=
    (AddEquiv.ofBijective (ScalarIndex.omega _)
      (ScalarIndex.omega_bijective _)).apply_symm_apply (reducedTrivialK μ D z)
  unfold reducedClass
  exact (map_point_class.{max u v,v} μ Y c trivialUnit.{u,v} rfl
    (reducedTrivialObj μ ScalarIndex.singletonGroup D)
    (reducedScalarEquiv μ D (ScalarIndex.omega_bijective _) z)).trans (congrArg _ homega)

end Bost.Criterion.Gamma
