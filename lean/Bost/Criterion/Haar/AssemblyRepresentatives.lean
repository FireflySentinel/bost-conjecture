module

public import Bost.Criterion.Haar.FiniteRepresentative
public import Bost.Criterion.Haar.Stages
public import Bost.Criterion.Haar.Objects
public import Bost.TopSide.Statement
public import Bost.KTheory.UncurryingCubes

@[expose] public noncomputable section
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

theorem representatives (F : Descent.{u,v} 𝕜 μ) (Y : CocompactSubspace G S)
    (x : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 Y) (A.susp m)) :
    ∃ (B : GAlgebra.{u} 𝕜 G), B.Admissible ∧
      ∃ (ι : B.carrier →⋆ₙₐ[𝕜] A.carrier) (hι : ∀ b, ‖ι b‖ ≤ ‖b‖)
        (he : ∀ (g : G) b, ι (B.action g b) = A.action g (ι b))
        (_ : (B.susp m).action.StronglyContinuous) (a r : ℕ) (p : _) (q : _),
        AssemblyRel μ A j F Y x B ι hι he a r p q := by
  have : SeparableSpace (functionAlgebra 𝕜 Y).carrier := (spaceObj 𝕜 Y).admissible.2.2
  have hstage := exists_stage (A := A) (B := functionAlgebra 𝕜 Y) («m» := m) x
    (S := ∅) countable_empty.isSeparable
  obtain ⟨D,y,_,⟨w⟩⟩ := hstage
  have : ((alg D).susp m).action.StronglyContinuous :=
    Suspension.stronglyContinuous_suspensionAction (alg D).action m
  obtain ⟨e,he⟩ := TopSide.exists_isCutoffProjection (𝕜 := 𝕜) μ Y
  let k := cutoffImage μ F Y ((alg D).susp m) (Quotient.mk _ y) e he
  obtain ⟨a,r,p,hp,hk⟩ := finite_representative k
  have hu := uncurryCube_spec μ (A := A) (C := alg D) (incl D) (incl_norm D) (incl_act D) (j := j) p hp
  exact ⟨alg D,(obj D).admissible,incl D,incl_norm D,incl_act D,inferInstance,
    a,r,p,_,⟨y,x,e,he,⟨w⟩,rfl,hk.symm⟩,hu⟩

end Stages

end Bost.Criterion.Haar
