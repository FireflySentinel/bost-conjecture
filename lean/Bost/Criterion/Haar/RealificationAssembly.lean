module

public import Bost.Criterion.Haar.RealificationAssemblyNatural
public import Bost.Criterion.Haar.RealificationAssemblySpace
public import Bost.Criterion.Haar.RealificationAssemblyStage
public import Bost.Criterion.Haar.RealificationAssemblyInjective
public import Bost.Criterion.Haar.RealificationAssemblyPreimage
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

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK

include K in
theorem assembly_realify_bijective (h : SeparableAssemblyAt.{u,v} ℂ μ) (hS : IsEGModel G S)
    (A : Obj.{u} ℂ G) : Function.Bijective (assembly μ S (Realify.obj A)) := by
  refine ⟨assembly_realify_injective μ K h hS A, fun y => ?_⟩
  have hs := (h S hS A).2
  have q := hs (crossedComparisonK μ K A y :)
  obtain ⟨z, hz⟩ := q
  revert hz
  refine Top.induction (P := fun z => assembly μ S A z = crossedComparisonK μ K A y →
    ∃ x, assembly μ S (Realify.obj A) x = y) ?_ z
  intro Y a hz
  exact ⟨_, assembly_realify_stage_preimage μ K A y Y a hz⟩

end Space

end Bost.Criterion.Haar
