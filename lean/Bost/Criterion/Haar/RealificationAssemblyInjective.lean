module

public import Bost.Criterion.Haar.RealificationAssemblyNatural
public import Bost.Criterion.Haar.RealificationAssemblySpace
public import Bost.Criterion.Haar.RealificationAssemblyStage
public import Bost.Criterion.Haar.RealificationAssemblyLift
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

include K in
theorem assembly_realify_injective (h : SeparableAssemblyAt.{u,v} ℂ μ) (hS : IsEGModel G S)
    (A : Obj.{u} ℂ G) : Function.Injective (assembly μ S (Realify.obj A)) := by
  intro x₁ x₂
  refine Top.induction₂ (P := fun x y => assembly μ S (Realify.obj A) x =
    assembly μ S (Realify.obj A) y → x = y) ?_ x₁ x₂
  intro Y b₁ b₂ hb
  obtain ⟨a₁, rfl⟩ := spaceClass_surjective Y A b₁
  obtain ⟨a₂, rfl⟩ := spaceClass_surjective Y A b₂
  have hc : assembly μ S A (Top.stage Y A a₁) = assembly μ S A (Top.stage Y A a₂) :=
    (assembly_spaceClass μ K Y a₁).symm.trans
      ((congrArg (crossedComparisonK μ K A) hb).trans (assembly_spaceClass μ K Y a₂))
  have hi : Top.stage Y A a₁ = Top.stage Y A a₂ := (h S hS A).1 hc
  exact (realifyLift_stage A Y a₁).symm.trans
    ((congrArg (realifyLift A) hi).trans (realifyLift_stage A Y a₂))

end Space

end Bost.Criterion.Haar
