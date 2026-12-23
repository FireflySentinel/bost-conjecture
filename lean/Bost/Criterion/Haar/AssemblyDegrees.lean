module

public import Bost.Criterion.Haar.AssemblyFormula
public import Bost.Criterion.Haar.AssemblyRepresentatives
public import Bost.KTheory.UncurryingClass

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open TopologicalSpace Topology Filter Set
open scoped ZeroAtInfty


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [SecondCountableTopology G] {A : GAlgebra.{u} 𝕜 G}
  [A.action.StronglyContinuous] [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)]

namespace Stages


variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]


variable {V W : CocompactSubspace G S}


open KTheory TopK

variable (j : ℤ)
local notation "m" => degreeDim 𝕜 j

attribute [local instance] strongSusp factSusp

local notation "IdA" => NonUnitalStarAlgHom.id 𝕜 A.carrier

def suspended :
    NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ (A.susp m)) 0 →+
    NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j := by
  have k := uncurryingKMap μ (A := A) (C := A) IdA (fun _ => le_rfl) (fun _ _ => rfl) (j := j)
  exact k

def allDegrees :
    Ktop.{u,v,u} 𝕜 S A j → NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j :=
  (suspended (A := A) μ j) ∘ (assemble (S := S) (A := A.susp m) μ)

theorem allDegrees_push (F : Descent.{u,v} 𝕜 μ) (hF : IsDescent μ F)
    (Y : CocompactSubspace G S)
    (x : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 Y) (A.susp m))
    (B : GAlgebra.{u} 𝕜 G) (hB : B.Admissible)
    (ι : B.carrier →⋆ₙₐ[𝕜] A.carrier) (hι : ∀ b, ‖ι b‖ ≤ ‖b‖)
    (he : ∀ (g : G) b, ι (B.action g b) = A.action g (ι b))
    [(B.susp m).action.StronglyContinuous]
    (z : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 Y) (B.susp m))
    (y : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 Y) (A.susp m))
    (w : KasparovCycle.PushWitness z.toKasparovCycle (suspHom ι hι m) y.toKasparovCycle)
    (h : (Quotient.mk _ y : GAlgebra.KK.{u,v,u} (functionAlgebra 𝕜 Y) (A.susp m)) =
      Quotient.mk _ x)
    (e : GAlgebra.Crossed μ (functionAlgebra 𝕜 Y)) (he' : IsCutoffProjection μ Y e) :
    allDegrees (A := A) (S := S) μ j (Ktop.mk 𝕜 S A j Y x) =
      suspended (A := A) μ j
        (suspendedMap μ j ι hι he (cutoffImage μ F Y (B.susp m) (Quotient.mk _ z) e he')) := by
  have h₁ := congrArg (suspended (A := A) μ j) (formula μ j ι hι he F hF Y x z y w h e he' hB)
  exact h₁

end Stages
end Bost.Criterion.Haar
