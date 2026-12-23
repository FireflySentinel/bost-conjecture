module

public import Bost.Criterion.Haar.StageAssembly
public import Bost.KTheory.UncurryingNaturality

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

local instance strongSusp (B : GAlgebra.{u} 𝕜 G) [B.action.StronglyContinuous] (r : ℕ) :
    (B.susp r).action.StronglyContinuous :=
  Suspension.stronglyContinuous_suspensionAction B.action r

local instance factSusp (B : GAlgebra.{u} 𝕜 G) [Fact (IsCStar 𝕜 B.carrier)] (r : ℕ) :
    Fact (IsCStar 𝕜 (B.susp r).carrier) :=
  ⟨Suspension.isCStar_c0 (Fact.out : IsCStar 𝕜 B.carrier)⟩

variable {B : GAlgebra.{u} 𝕜 G}
  (ι : B.carrier →⋆ₙₐ[𝕜] A.carrier) (hι : ∀ b, ‖ι b‖ ≤ ‖b‖)
  (he : ∀ (g : G) b, ι (B.action g b) = A.action g (ι b))
  [(B.susp (degreeDim 𝕜 j)).action.StronglyContinuous]

def suspendedSource (hB : B.Admissible) : Obj.{u} 𝕜 G where
  alg := B.susp m
  admissible := admissible_susp hB m

def suspendedArrow (hB : B.Admissible) (he : ∀ (g : G) b, ι (B.action g b) = A.action g (ι b)) :
    Arrow (suspendedSource j hB) (A.susp m) where
  hom := suspHom ι hι m
  eqv := suspendedCoefficient_equivariant ι hι he (j := j)

local notation "P" => GAlgebra.Crossed μ (B.susp m)
local notation "PA" => GAlgebra.Crossed μ (A.susp m)

def suspendedMap :
    NonUnitalK.{max u v} 𝕜 (I := P) 0 →+ NonUnitalK.{max u v} 𝕜 (I := PA) 0 :=
  nonUnitalKComparisonMap (crossedSuspendedCoefficient μ ι hι he (j := j))
    (continuous_crossedSuspendedCoefficient μ ι hι he (j := j)) 0

theorem formula (F : Descent.{u,v} 𝕜 μ) (hF : IsDescent μ F) (Y : CocompactSubspace G S)
    (x : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 Y) (A.susp m))
    (z : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 Y) (B.susp m))
    (y : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 Y) (A.susp m))
    (w : KasparovCycle.PushWitness z.toKasparovCycle (suspHom ι hι m) y.toKasparovCycle)
    (h : (Quotient.mk _ y : GAlgebra.KK.{u,v,u} (functionAlgebra 𝕜 Y)
      (A.susp m)) = Quotient.mk _ x)
    (e : GAlgebra.Crossed μ (functionAlgebra 𝕜 Y)) (he' : IsCutoffProjection μ Y e)
    (hB : B.Admissible) :
    assemble (S := S) (A := A.susp m) μ (pointClass Y x) =
      suspendedMap μ j ι hι he (cutoffImage μ F Y (B.susp m) (Quotient.mk _ z) e he') := by
  let Z := suspendedSource j hB
  let f : Arrow Z (A.susp m) := suspendedArrow j ι hι hB he
  have w' : Arrow.Push (X := spaceObj 𝕜 Y) (Y := Z) z f y := w
  have h₁ := (value_congr μ (V := Y) h).symm.trans (value_push μ w')
  have h₂ := congrArg (f.kmap μ) (assembly_formula μ S F hF (A := Z) Y
    (cls (X := spaceObj 𝕜 Y) (Y := Z) z) e he')
  have h₃ := h₁.trans h₂
  exact h₃

end Stages
end Bost.Criterion.Haar
