module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public section

noncomputable section
open Set

namespace Bost.Analytic

variable {𝕜 E B C : Type*} [RCLike 𝕜]
    [NonUnitalNormedRing E] [NormedSpace 𝕜 E] [StarRing E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [ContinuousStar B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [ContinuousStar C] [CompleteSpace C]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C]
    (e : E →⋆ₙₐ[𝕜] B) (f : E →⋆ₙₐ[𝕜] C)
    (he : DenseRange e) (h : ∀ x, ‖f x‖ ≤ ‖e x‖)

local notation "F" => (f : E →ₗ[𝕜] C)
local notation "J" => (e : E →ₗ[𝕜] B)
local notation "U" => LinearMap.extendOfNorm (F) (J)

omit [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [ContinuousStar B] [IsScalarTower 𝕜 B B]
    [SMulCommClass 𝕜 B B] [ContinuousStar C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] in
include he h in
theorem extendOfNorm_star_apply (x : E) : (U) (e x) = f x :=
  LinearMap.extendOfNorm_eq (e := J) (f := F) he ⟨1, fun y => by rw [one_mul]; exact h y⟩ x

def extendDenseStarHom : B →⋆ₙₐ[𝕜] C where
  toFun := U
  map_zero' := map_zero (U)
  map_add' := map_add (U)
  map_smul' := map_smul (U)
  map_mul' := by
    let T := U
    have hClosed : IsClosed {z : B × B | T (z.1*z.2) = T z.1*T z.2} :=
      isClosed_eq (T.continuous.comp (continuous_fst.mul continuous_snd))
        ((T.continuous.comp continuous_fst).mul (T.continuous.comp continuous_snd))
    refine he.induction_on₂ hClosed (fun x y => ?_)
    change T (e x * e y) = T (e x) * T (e y)
    rw [← map_mul, extendOfNorm_star_apply e f he h, extendOfNorm_star_apply e f he h,
      extendOfNorm_star_apply e f he h, map_mul]
  map_star' := by
    let T := U
    have hClosed : IsClosed {z : B | T (star z) = star (T z)} :=
      isClosed_eq (T.continuous.comp continuous_star) (continuous_star.comp T.continuous)
    intro x
    refine he.induction_on x hClosed (fun z => ?_)
    change T (star (e z)) = star (T (e z))
    rw [← map_star, extendOfNorm_star_apply e f he h, extendOfNorm_star_apply e f he h, map_star]

omit [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] in
theorem extendDenseStarHom_apply (x : E) : extendDenseStarHom e f he h (e x) = f x :=
  extendOfNorm_star_apply e f he h x

omit [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] in
theorem continuous_extendDenseStarHom : Continuous (extendDenseStarHom e f he h) :=
  (U).continuous

omit [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] in
theorem norm_extendDenseStarHom_le (x : B) : ‖extendDenseStarHom e f he h x‖ ≤ ‖x‖ := by
  change ‖(U) x‖ ≤ ‖x‖
  simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le (e := J) (f := F) he 1
    (fun y => by rw [one_mul]; exact h y) x

end Bost.Analytic
