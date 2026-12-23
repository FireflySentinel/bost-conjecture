module

public import Bost.KK.BottTensorBase

@[expose] public section

noncomputable section

set_option Elab.async false

open TensorProduct ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.KK.BottTensor

open Analytic Statement RealCStar Fiber.PreHilbert Criterion.Universal

universe u v
variable {𝕜 : Type} [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

variable (N : Type v) [NonUnitalNormedRing N] [StarRing N] [CStarRing N]
  [NormedSpace 𝕜 N] [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N]
  [CompleteSpace N] [Fact (IsCStar 𝕜 N)] (M : HilbertModule 𝕜 N)

local instance : Fact (IsCStar 𝕜 𝕜) := ⟨scalar_isCStar⟩
local notation "L" => HilbertTensor.hilb (𝕜 := 𝕜) M H
local notation "P" => HilbertTensor.pre (𝕜 := 𝕜) M H
local notation "U" => scalarModule (𝕜 := 𝕜) H

local instance : StarRing (U).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable U
local instance : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

local instance : CStarRing (U).adjointable := adjointableCStarRing U
local instance : CStarRing (L).adjointable := adjointableCStarRing L
local instance : CompleteSpace (U).adjointable := adjointableCompleteSpace U
local instance : CompleteSpace (L).adjointable := adjointableCompleteSpace L

omit [CompleteSpace H] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem pair_adjoint_of_tmul (f g : H ⊗[𝕜] M.V →ₗ[𝕜] H ⊗[𝕜] M.V)
    (h : ∀ v n w m, HilbertTensor.pairSL M H (f (v ⊗ₜ n)) (w ⊗ₜ m) =
      HilbertTensor.pairSL M H (v ⊗ₜ n) (g (w ⊗ₜ m))) (x y : H ⊗[𝕜] M.V) :
    HilbertTensor.pairSL M H (f x) y = HilbertTensor.pairSL M H x (g y) := by
  induction x with
  | tmul v n =>
    induction y with
    | tmul w m => exact h v n w m
    | add y y' hy hy' => simp only [map_add,hy,hy']
  | add x x' hx hx' => rw [map_add f,HilbertTensor.pairSL_add_left,HilbertTensor.pairSL_add_left,hx,hx']

def scalarAlgCLM : (H →L[𝕜] H) →ₐ[𝕜] Module.End 𝕜 (H ⊗[𝕜] M.V) :=
  (Module.End.rTensorAlgHom 𝕜 H M.V).comp
    {toFun T := T.toLinearMap
     map_one' := rfl
     map_mul' _ _ := rfl
     map_zero' := rfl
     map_add' _ _ := rfl
     commutes' _ := rfl}

omit [CompleteSpace H] [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N]
  [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem scalarAlgCLM_tmul (T : H →L[𝕜] H) (v : H) (n : M.V) :
    scalarAlgCLM H N M T (v ⊗ₜ n) = T v ⊗ₜ n := rfl

theorem scalarAlgCLM_adjoint (T : H →L[𝕜] H) (x y : H ⊗[𝕜] M.V) :
    (P).pair (scalarAlgCLM H N M T x) y = (P).pair x (scalarAlgCLM H N M (star T) y) := by
  apply pair_adjoint_of_tmul H N M _ _
  intro v n w m
  rw [scalarAlgCLM_tmul,scalarAlgCLM_tmul,HilbertTensor.pairSL_tmul,HilbertTensor.pairSL_tmul]
  exact congrArg (fun c : 𝕜 => c • M.inner n m) (ContinuousLinearMap.adjoint_inner_right T v w).symm

theorem CLM_factor (T : H →L[𝕜] H) :
    ∃ R : H →L[𝕜] H, squareComplement (𝕜 := 𝕜) T = star R * R := by
  obtain ⟨R,hR⟩ := adjointable_factor U (scalarAdj H T)
  have hstar : ∀ T : (U).adjointable, (star T).val = star T.val := by
    intro T
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left 𝕜
    intro w
    exact ((U).isAdjoint_star T w v).symm.trans (ContinuousLinearMap.adjoint_inner_right T.val w v).symm
  refine ⟨R.val,?_⟩
  let _ : NormedAlgebra ℝ (H →L[𝕜] H) := NormedAlgebra.restrictScalars ℝ 𝕜 _
  have he := congrArg Subtype.val hR
  change (algebraMap ℝ (H →L[𝕜] H) (‖T‖^2)) - (star (scalarAdj H T)).val * T =
    (star R).val * R.val at he
  rw [hstar,hstar] at he
  exact he

def scalarAmpCLM' : (H →L[𝕜] H) →⋆ₐ[𝕜] (L).adjointable :=
  (P).mapHomReal (scalarAlgCLM H N M) (scalarAlgCLM_adjoint H N M) (CLM_factor H)

theorem scalarAmpCLM'_tmul (T : H →L[𝕜] H) (v : H) (n : M.V) :
    (scalarAmpCLM' H N M T).val (HilbertTensor.tmul M H v n) = HilbertTensor.tmul M H (T v) n :=
  (P).mapCLMReal_embed (scalarAlgCLM H N M) (scalarAlgCLM_adjoint H N M) (CLM_factor H) T (v ⊗ₜ n)

theorem scalarAmpCLM'_norm_le (T : H →L[𝕜] H) : ‖scalarAmpCLM' H N M T‖ ≤ ‖T‖ :=
  (P).norm_mapCLMReal_le (scalarAlgCLM H N M) (scalarAlgCLM_adjoint H N M) (CLM_factor H) T

end Bost.KK.BottTensor
