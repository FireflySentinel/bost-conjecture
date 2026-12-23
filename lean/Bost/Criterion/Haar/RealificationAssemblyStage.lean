module

public import Bost.Criterion.Haar.RealificationAssemblyNatural
public import Bost.Criterion.Haar.RealificationAssemblySpace
public import Bost.Criterion.Haar.AssemblySeparable
public import Bost.Criterion.Haar.Assembly
public import Bost.Criterion.Haar.Lift
public import Bost.Criterion.Naturality
public import Bost.KK.Realify.Adjunction
public import Bost.KK.Complexify.FunctionForms
public import Bost.KK.Complexify.InducedComparison
public import Bost.LocallyCompact.HaarFunctoriality
public import Bost.Analytic.IdempotentKZero
public import Bost.Analytic.NonUnitalKFunctoriality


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

section Space

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

attribute [local instance] spaceRealContinuous spaceComplexContinuous

theorem assembly_spaceClass (Y : CocompactSubspace G S) {A : Obj.{u} ℂ G}
    (a : spaceObj ℂ Y ⟶ A) :
    crossedComparisonK μ K A
        (assembly μ S (Realify.obj A) (Top.stage Y (Realify.obj A) (spaceClass Y a))) =
      assembly μ S A (Top.stage Y A a) := by
  have h₁ : assembly μ S (Realify.obj A) (Top.stage Y (Realify.obj A) (spaceClass Y a)) =
      liftK μ 0 (spaceClass Y a) (cutoff μ ℝ Y) := assembly_stage μ S Y (spaceClass Y a)
  have h₂ : assembly μ S A (Top.stage Y A a) = liftK μ 0 a (cutoff μ ℂ Y) :=
    assembly_stage μ S Y a
  have h₃ : liftK μ 0 (spaceClass Y a) (cutoff μ ℝ Y) =
      liftK μ 0 (Realify.classMap a) (liftK μ 0 (ofHom (spaceHom Y)) (cutoff μ ℝ Y)) :=
    DFunLike.congr_fun (liftK_comp μ 0 (ofHom (spaceHom Y)) (Realify.classMap a)) (cutoff μ ℝ Y)
  exact (congrArg (crossedComparisonK μ K A) (h₁.trans h₃)).trans
    ((crossedComparisonK_natural μ K a _).trans
      ((congrArg (liftK μ 0 a) (crossedComparisonK_point μ K Y)).trans h₂.symm))

end Space

end Bost.Criterion.Haar
