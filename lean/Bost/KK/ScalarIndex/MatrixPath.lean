module

public import Bost.KK.ScalarIndex.ProjectionPath
public import Bost.KK.ScalarIndex.ProjectionCycle
public import Bost.KK.ScalarIndex.MatrixContinuity

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped Classical unitInterval

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] (B : Type u) [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  (ι : Type) [Fintype ι]

local notation "H" => freeModule (𝕜 := 𝕜) B ι
local notation "D" => HilbertModule.adjointable H
local notation "M" => Matrix ι ι (Unitization 𝕜 B)

theorem continuous_matrixProjection (a : I → M) (ha : ∀ t, a t*a t=a t)
    (hf : ∀ i j, Continuous (fun t => (a t i j).fst))
    (hs : ∀ i j, Continuous (fun t => (a t i j).snd)) :
    Continuous (fun t => matrixProjection B ι (a t)) := by
  apply continuous_orthogonalIdempotent (adjointable_isCStar (H))
    (continuous_matrixAdj B ι a hf hs)
  intro t
  rw [← map_mul,ha]

variable (G : Type v) [Group G] [TopologicalSpace G] [SeparableSpace B]
  (p q : I → Matrix ι ι (Unitization 𝕜 B))
  (hp : ∀ t, p t*p t=p t) (hq : ∀ t, q t*q t=q t)
  (he : ∀ t i j,(p t i j).fst=(q t i j).fst)
  (pc : Continuous (fun t => matrixProjection B ι (p t)))
  (qc : Continuous (fun t => matrixProjection B ι (q t)))

def relativeProjectionHomotopy : ContinuousKasparovHomotopy
    (relativeProjectionCycle B ι G (p 0) (q 0) (hp 0) (hq 0) (he 0))
    (relativeProjectionCycle B ι G (p 1) (q 1) (hp 1) (hq 1) (he 1)) :=
  projectionPathHomotopy (trivialModule B ι G) (freeModule_countablyGenerated (𝕜 := 𝕜) B ι)
    ⟨fun t => matrixProjection B ι (p t),pc⟩ ⟨fun t => matrixProjection B ι (q t),qc⟩
    (fun t => matrixProjection_idem B ι (p t) (hp t)) (fun t => matrixProjection_idem B ι (q t) (hq t))
    (fun t => matrixProjection_star B ι (p t) (hp t)) (fun t => matrixProjection_star B ι (q t) (hq t))
    (fun _ g => trivialModule_translate B ι G g _) (fun _ g => trivialModule_translate B ι G g _)
    (fun t => matrixProjection_compact B ι (p t) (q t) (hp t) (hq t) (he t))

end Bost.KK.ScalarIndex
