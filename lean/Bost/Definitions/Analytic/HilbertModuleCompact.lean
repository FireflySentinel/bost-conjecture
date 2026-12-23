module

public import Definitions.Analytic.HilbertModule

@[expose] public noncomputable section

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace 𝕜 B] (M : HilbertModule 𝕜 B)

def rankOne (x y : M.V) : M.V →L[𝕜] M.V :=
  ({ toFun := fun z => M.right (M.inner y z) x
     map_add' := fun z w => by rw [M.inner_add, map_add, add_apply]
     map_smul' := fun r z => by rw [M.inner_smul, map_smul, smul_apply, RingHom.id_apply] } : M.V →ₗ[𝕜] M.V).mkContinuous
    (‖x‖ * ‖y‖) (fun z => by
      change ‖M.right (M.inner y z) x‖ ≤ _
      calc
        _ ≤ ‖M.inner y z‖ * ‖x‖ := M.right_bound _ _
        _ ≤ (‖y‖ * ‖z‖) * ‖x‖ := mul_le_mul_of_nonneg_right (M.inner_bound y z) (norm_nonneg _)
        _ = (‖x‖ * ‖y‖) * ‖z‖ := by ring)

def compactOperators : Submodule 𝕜 (M.V →L[𝕜] M.V) :=
  (Submodule.span 𝕜 (Set.range fun p : M.V × M.V => M.rankOne p.1 p.2)).topologicalClosure

end Bost.Analytic.HilbertModule
