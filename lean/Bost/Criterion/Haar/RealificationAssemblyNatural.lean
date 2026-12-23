module

public import Bost.Criterion.Haar.RealificationAssemblyComparison
public import Bost.Criterion.Haar.RealificationAssemblyFunctor

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.TopK.map Bost.Analytic.scalarQuotient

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

variable (K : KScalarComparison.{max u v})

private def comparisonComponent (A : Obj.{u} ℂ G) :
    (realifyClassFunctor ⋙ liftKFunctor μ ℝ).obj A ⟶ (liftKFunctor μ ℂ).obj A :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x => crossedComparisonK μ K A x)
    (fun x y => map_add (crossedComparisonK μ K A) x y))

theorem crossedComparisonK_natural {A B : Obj.{u} ℂ G} (a : A ⟶ B)
    (x : NonUnitalK ℝ (I := GAlgebra.Crossed μ (Realify.obj A).alg) 0) :
    crossedComparisonK μ K B (liftK μ 0 (Realify.classMap a) x) =
      liftK μ 0 a (crossedComparisonK μ K A x) := by
  have h := Criterion.naturality (U := realifyClassFunctor ⋙ liftKFunctor μ ℝ) (V := liftKFunctor μ ℂ)
    (comparisonComponent μ K) (fun {A B} f => by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro y
      have e₁ := (congrArg (liftK μ 0) (Realify.classMap_ofHom f)).trans (liftK_ofHom μ 0 (Realify.hom f))
      exact ((congrArg (crossedComparisonK μ K B) (DFunLike.congr_fun e₁ y)).trans
        (crossedComparisonK_hom μ K f y)).trans
        (DFunLike.congr_fun (liftK_ofHom μ 0 f) (crossedComparisonK μ K A y)).symm) a
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h) x

end Bost.Criterion.Haar
