module

public import Bost.Statement.Assembly
public import Bost.Statement.Reduced
public import Bost.Corollaries.Envelope

@[expose] public section

noncomputable section
open scoped Classical
open MeasureTheory MeasureTheory.Measure Bost.TopK Bost.Spec

namespace Bost.Statement

open Analytic LocallyCompact

universe u v w

section Assembly

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  [NeZero (BottData.c 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous]
  (j : ℤ)
  {D : Type*} [NonUnitalNormedRing D] [NormedSpace 𝕜 D]
  [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]
  (i : GAlgebra.Crossed μ A →ₙₐ[𝕜] D) (hi : Continuous i)

def IsComparisonAssembly (F : Descent.{u,v} 𝕜 μ)
    (m : Ktop.{u,v,u} 𝕜 X A j → NonUnitalK 𝕜 (I := D) j) : Prop :=
  ∀ (Y : CocompactSubspace G X) (x : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 Y)
      (A.susp (degreeDim 𝕜 j)))
    (B : GAlgebra.{u} 𝕜 G), B.Admissible →
      ∀ (ι : B.carrier →⋆ₙₐ[𝕜] A.carrier) (hι : ∀ b, ‖ι b‖ ≤ ‖b‖)
        (he : ∀ (g : G) b, ι (B.action g b) = A.action g (ι b))
        [(B.susp (degreeDim 𝕜 j)).action.StronglyContinuous] (a r : ℕ) (p) (q),
        AssemblyRel μ A j F Y x B ι hι he a r p q →
          (m (Ktop.mk 𝕜 X A j Y x)).val =
            classAt (𝕜 := 𝕜) (j := j) a (onCubes (unitizedComparisonContinuous i hi) q)

def AssemblyComparisonResult : Prop :=
  (∃ F : Descent.{u,v} 𝕜 μ, IsDescent μ F) ∧
  ∀ F : Descent.{u,v} 𝕜 μ, IsDescent μ F →
    (∃ m : Ktop.{u,v,u} 𝕜 X A j → NonUnitalK 𝕜 (I := D) j,
      IsComparisonAssembly μ A j i hi F m) ∧
    ∀ m : Ktop.{u,v,u} 𝕜 X A j → NonUnitalK 𝕜 (I := D) j,
      IsComparisonAssembly μ A j i hi F m →
      (Function.Injective m ↔ Function.Injective (nonUnitalKComparisonMap i hi j)) ∧
      (Function.Surjective m ↔ Function.Surjective (nonUnitalKComparisonMap i hi j))

end Assembly

section Statements

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

def ComparisonTheorem : Prop :=
  ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [ProperSMul G X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X], IsEGModel G X →
    ∀ (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous] [A.action.PreservesStar],
    IsCStar 𝕜 A.carrier → ∀ j : ℤ,
      AssemblyComparisonResult.{u, v} (X := X) μ A j
        (toReduced μ A).toNonUnitalAlgHom (continuous_toReduced μ A)

def MaximalTheorem : Prop :=
  ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [ProperSMul G X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X], IsEGModel G X →
    ∀ (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous] [A.action.PreservesStar],
    IsCStar 𝕜 A.carrier → ∀ j : ℤ,
      AssemblyComparisonResult.{u, v} (X := X) μ A j
        (Corollaries.toMax 𝕜 (GAlgebra.Crossed μ A)).toNonUnitalAlgHom
        (Corollaries.continuous_toMax 𝕜 (GAlgebra.Crossed μ A))

end Statements

end Bost.Statement
