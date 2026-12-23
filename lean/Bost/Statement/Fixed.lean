module

public import Bost.Statement.Assembly

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Bost.TopK Bost.Spec

namespace Bost.Statement

universe u v

def BostAt (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MulAction G X]
      [ContinuousSMul G X] [ProperSMul G X] [T2Space X] [LocallyCompactSpace X]
      [SecondCountableTopology X], IsEGModel G X →
    ∀ (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous], A.action.PreservesStar →
      IsCStar 𝕜 A.carrier → ∀ j : ℤ,
      (∃ F : Descent.{u,v} 𝕜 μ, IsDescent μ F) ∧
      ∀ F : Descent.{u,v} 𝕜 μ, IsDescent μ F →
        ∃ m : Ktop.{u, v, u} 𝕜 X A j → Analytic.NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j,
          IsAssembly μ A j F m ∧ Function.Bijective m

end Bost.Statement
