module

public import Bost.Amenable.HigsonKasparovNuclearBlock
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public noncomputable section

open Filter Topology TopologicalSpace Set OAI.WeakPureInfiniteness
open scoped CStarAlgebra ComplexOrder ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Lifting

local instance encodeRealModule {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : Type*} [Fintype n] :
    Module ℝ (CStarMatrix n n A) := Module.complexToReal _

variable {X : Type*} [TopologicalSpace X]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {d n : ℕ} (Φ : CStarMatrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ] (V →L[ℂ] V))

def encodeMap (y : Fin n → X) :
    C₀(X, V →L[ℂ] V) →L[ℂ] CStarMatrix (Fin (n * d)) (Fin (n * d)) ℂ :=
  LinearMap.mkContinuous
    { toFun := evaluationBlock Φ y, map_add' := map_add (evaluationBlock Φ y),
      map_smul' := map_smul (evaluationBlock Φ y) } 1 fun f => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le (evaluationBlock Φ y) f

theorem encodeMap_norm (y : Fin n → X) : ‖encodeMap Φ y‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Bost.Amenable.HigsonKasparov.Lifting
