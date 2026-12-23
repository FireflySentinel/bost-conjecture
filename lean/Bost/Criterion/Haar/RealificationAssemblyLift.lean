module

public import Bost.Criterion.Haar.RealificationAssemblyNatural
public import Bost.Criterion.Haar.RealificationAssemblySpace
public import Bost.Criterion.Haar.RealificationAssemblyStage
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

def realifyLift (A : Obj.{u} ℂ G) : Top.space S A → Top.space S (Realify.obj A) :=
  Quot.lift (fun p => Top.stage p.1 (Realify.obj A) (spaceClass p.1 p.2)) fun p q hpq => by
    obtain ⟨hle, x, hx, hy⟩ := hpq
    have hq : (show spaceObj ℂ q.1 ⟶ A from q.2) =
        ofHom (restrict (𝕜 := ℂ) hle) ≫ (show spaceObj ℂ p.1 ⟶ A from p.2) :=
      hy.trans ((restrict_class (D := A) hle x).symm.trans
        (congrArg (fun z : spaceObj ℂ p.1 ⟶ A => ofHom (restrict (𝕜 := ℂ) hle) ≫ z) hx.symm))
    exact (Top.step hle (spaceClass p.1 p.2)).trans
      ((congrArg (Top.stage q.1 (Realify.obj A)) (spaceClass_restrict hle p.2)).trans
        (congrArg (fun z => Top.stage q.1 (Realify.obj A) (spaceClass q.1 z)) hq.symm))

omit [MeasurableSpace G] [BorelSpace G] [BottData ℝ] [NeZero (BottData.d ℝ)]
    [NeZero (BottData.c ℝ)] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    [ProperSMul G S] in
theorem realifyLift_stage (A : Obj.{u} ℂ G) (Y : CocompactSubspace G S) (a : spaceObj ℂ Y ⟶ A) :
    realifyLift A (Top.stage Y A a) = Top.stage Y (Realify.obj A) (spaceClass Y a) := rfl

end Space

end Bost.Criterion.Haar
