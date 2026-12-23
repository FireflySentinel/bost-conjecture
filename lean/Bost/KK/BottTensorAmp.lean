module

public import Bost.KK.BottTensorDirect

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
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

def scalarAlg : (U).adjointable →ₐ[𝕜] Module.End 𝕜 (H ⊗[𝕜] M.V) :=
  (Module.End.rTensorAlgHom 𝕜 H M.V).comp (endHom U)

omit [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N]
  [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem scalarAlg_tmul (T : (U).adjointable) (v : H) (n : M.V) :
    scalarAlg H N M T (v ⊗ₜ n) = T.val v ⊗ₜ n := rfl

theorem scalarAlg_adjoint (T : (U).adjointable) (x y : H ⊗[𝕜] M.V) :
    (P).pair (scalarAlg H N M T x) y = (P).pair x (scalarAlg H N M (star T) y) := by
  apply pair_adjoint_of_tmul H N M _ _
  intro v n w m
  rw [scalarAlg_tmul,scalarAlg_tmul,HilbertTensor.pairSL_tmul,HilbertTensor.pairSL_tmul]
  exact congrArg (fun c : 𝕜 => c • (M.inner n m)) ((U).isAdjoint_star T v w)

def scalarAmp : (U).adjointable →⋆ₐ[𝕜] (L).adjointable :=
  mapAdjointable U P (scalarAlg H N M) (scalarAlg_adjoint H N M)

theorem scalarAmp_tmul (T : (U).adjointable) (v : H) (n : M.V) :
    (scalarAmp H N M T).val (HilbertTensor.tmul M H v n) = HilbertTensor.tmul M H (T.val v) n :=
  mapAdjointable_embed U P (scalarAlg H N M) (scalarAlg_adjoint H N M) T (v ⊗ₜ n)

theorem scalarAmp_norm_le (T : (U).adjointable) : ‖scalarAmp H N M T‖ ≤ ‖T‖ :=
  mapAdjointable_norm_le U P (scalarAlg H N M) (scalarAlg_adjoint H N M) T

def coeffAlg : (M).adjointable →ₐ[𝕜] Module.End 𝕜 (H ⊗[𝕜] M.V) :=
  (Module.End.lTensorAlgHom 𝕜 M.V H).comp (endHom M)

omit [CompleteSpace H] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N]
  [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem coeffAlg_tmul (T : (M).adjointable) (v : H) (n : M.V) :
    coeffAlg H N M T (v ⊗ₜ n) = v ⊗ₜ T.val n := rfl

omit [CompleteSpace H] in
theorem coeffAlg_adjoint (T : (M).adjointable) (x y : H ⊗[𝕜] M.V) :
    (P).pair (coeffAlg H N M T x) y = (P).pair x (coeffAlg H N M (star T) y) := by
  apply pair_adjoint_of_tmul H N M _ _
  intro v n w m
  rw [coeffAlg_tmul,coeffAlg_tmul,HilbertTensor.pairSL_tmul,HilbertTensor.pairSL_tmul]
  exact congrArg (fun a : N => inner 𝕜 v w • a) ((M).isAdjoint_star T n m)

def coeffAmp : (M).adjointable →⋆ₐ[𝕜] (L).adjointable :=
  mapAdjointable M P (coeffAlg H N M) (coeffAlg_adjoint H N M)

omit [CompleteSpace H] in
theorem coeffAmp_tmul (T : (M).adjointable) (v : H) (n : M.V) :
    (coeffAmp H N M T).val (HilbertTensor.tmul M H v n) = HilbertTensor.tmul M H v (T.val n) :=
  mapAdjointable_embed M P (coeffAlg H N M) (coeffAlg_adjoint H N M) T (v ⊗ₜ n)

omit [CompleteSpace H] in
theorem coeffAmp_norm_le (T : (M).adjointable) : ‖coeffAmp H N M T‖ ≤ ‖T‖ :=
  mapAdjointable_norm_le M P (coeffAlg H N M) (coeffAlg_adjoint H N M) T

theorem scalarAmp_coeffAmp_comm (S : (U).adjointable) (T : (M).adjointable) :
    Commute (scalarAmp H N M S) (coeffAmp H N M T) := by
  apply Subtype.ext
  apply HilbertTensor.ext_tmul M H
  intro v n
  change (scalarAmp H N M S).val ((coeffAmp H N M T).val (HilbertTensor.tmul M H v n)) =
    (coeffAmp H N M T).val ((scalarAmp H N M S).val (HilbertTensor.tmul M H v n))
  rw [coeffAmp_tmul,scalarAmp_tmul,scalarAmp_tmul,coeffAmp_tmul]

def scalarAmpCLM : (U).adjointable →L[𝕜] ((L).V →L[𝕜] (L).V) :=
  ({toFun T := (scalarAmp H N M T).val
    map_add' T S := by rw [map_add]; rfl
    map_smul' c T := by rw [map_smul]; rfl} : (U).adjointable →ₗ[𝕜] _).mkContinuous 1
      (fun T => by rw [one_mul]; exact scalarAmp_norm_le H N M T)

def coeffAmpCLM : (M).adjointable →L[𝕜] ((L).V →L[𝕜] (L).V) :=
  ({toFun T := (coeffAmp H N M T).val
    map_add' T S := by rw [map_add]; rfl
    map_smul' c T := by rw [map_smul]; rfl} : (M).adjointable →ₗ[𝕜] _).mkContinuous 1
      (fun T => by rw [one_mul]; exact coeffAmp_norm_le H N M T)

omit [CompleteSpace H] in
theorem coeffAmp_rankOne_compact [FiniteDimensional 𝕜 H] (x y : M.V) :
    (coeffAmp H N M (M.adjointableRankOne x y)).val ∈ (L).compactOperators := by
  let B := stdOrthonormalBasis 𝕜 H
  have he : (coeffAmp H N M (M.adjointableRankOne x y)).val =
      ∑ i, (L).rankOne (HilbertTensor.tmul M H (B i) x) (HilbertTensor.tmul M H (B i) y) := by
    apply HilbertTensor.ext_tmul M H
    intro v n
    rw [coeffAmp_tmul,_root_.sum_apply]
    change HilbertTensor.tmul M H v (M.rankOne x y n) = _
    rw [M.rankOne_apply]
    have hterm (i : Fin (Module.finrank 𝕜 H)) :
        (L).rankOne (HilbertTensor.tmul M H (B i) x) (HilbertTensor.tmul M H (B i) y)
          (HilbertTensor.tmul M H v n) =
          HilbertTensor.tmul M H (inner 𝕜 (B i) v • B i) (M.right (M.inner y n) x) := by
      rw [HilbertModule.rankOne_apply,HilbertTensor.inner_tmul,HilbertTensor.right_tmul_eq,
        map_smul,smul_apply,map_smul,map_smul,smul_apply]
    simp only [hterm,← _root_.sum_apply,← map_sum,_root_.OrthonormalBasis.sum_repr']
  rw [he]
  exact Submodule.sum_mem _ fun i _ => (L).rankOne_mem_compact _ _

end Bost.KK.BottTensor
