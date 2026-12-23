module

public import Bost.Statement.Fixed
public import Bost.Criterion.Haar.GeneralAssembly
public import Bost.KTheory.HaarUncurrying

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
open MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [SecondCountableTopology G] {A : GAlgebra.{u} 𝕜 G}
  [A.action.StronglyContinuous] [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)]

namespace Stages

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

open KTheory

variable (j : ℤ)
local notation "m" => degreeDim 𝕜 j

attribute [local instance] strongSusp factSusp

theorem allDegrees_bijective
    (h : ∀ Y : Obj.{u} 𝕜 G, Function.Bijective (assembly μ S Y)) :
    Function.Bijective (allDegrees (A := A) (S := S) μ j) := by
  have h₁ : Function.Bijective (suspended (A := A) μ j) := by
    have h₀ := uncurryingKMap_bijective μ A j
    exact h₀
  have h₂ := assemble_bijective (S := S) (A := A.susp m) μ (fun D => h (obj D))
  have h₃ := h₁.comp h₂
  exact h₃

end Stages

def SeparableAssemblyAt (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NeZero (BottData.c 𝕜)]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] : Prop :=
  ∀ (S : Type u)
    [TopologicalSpace S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] [T2Space S]
    [LocallyCompactSpace S] [SecondCountableTopology S], IsEGModel G S →
    ∀ Y : Obj.{u} 𝕜 G, Function.Bijective (assembly μ S Y)

private theorem exists_descent {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] :
    ∃ F : Descent.{u,v} 𝕜 μ, IsDescent μ F :=
  ⟨descent.{u,v} (𝕜 := 𝕜) μ, isDescent.{u,v} (𝕜 := 𝕜) μ⟩

private theorem exists_bijective {M L : Type*} (f : M → L) (P : (M → L) → Prop) (hp : P f)
    (hb : Function.Bijective f) : ∃ g, P g ∧ Function.Bijective g := ⟨f, hp, hb⟩

theorem bost_at_of_separable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ]
    (h : SeparableAssemblyAt.{u,v} 𝕜 μ) : BostAt.{u,v} 𝕜 μ := by
  intro X _ _ _ _ _ _ _ hX A _ hA hC j
  let : A.action.PreservesStar := hA
  let : Fact (IsCStar 𝕜 A.carrier) := ⟨hC⟩
  constructor
  · have h₀ := exists_descent.{u,v} μ 𝕜
    exact h₀
  intro F hF
  have hx := exists_bijective (Stages.allDegrees (A := A) (S := X) μ j)
  have hv := Stages.isAssembly.{u,v} (𝕜 := 𝕜) (A := A) (S := X) μ j F hF
  have hs := h X hX
  have hb := Stages.allDegrees_bijective (𝕜 := 𝕜) (A := A) (S := X) μ j
  exact hx _ hv (hb hs)

end Bost.Criterion.Haar
