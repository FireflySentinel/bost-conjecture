module

public import Bost.KK.External.TensorOperator

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap Filter
open scoped CStarAlgebra Topology

namespace Bost.KK.External.TensorModel

universe u

variable {B N L₀ : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra L₀]
  {M : HilbertModule.{0,u,u} ℂ B}
  {e : ModuleEmbedding (N := N) (L₀ := L₀) M} (o : OperatorEmbedding e)

local notation "H" => hilb e


theorem norm_ampOp_le (T : M.adjointable) : ‖ampOp o T‖ ≤ ‖T‖ :=
  (norm_restrictOp_le e _ _).trans ((norm_unitizedLeft_le (D := N) (o.corner T : Unitization ℂ L₀)).trans
    ((Unitization.norm_inr (o.corner T)).le.trans (NonUnitalStarAlgHom.norm_apply_le o.corner T)))

variable (e) in
theorem norm_lmulOp_le (n : N) : ‖lmulOp e n‖ ≤ ‖n‖ :=
  (norm_restrictOp_le e _ _).trans ((norm_unitizedRight_le (A := L₀) (n : Unitization ℂ N)).trans_eq
    (Unitization.norm_inr n))

theorem ampNorm (T : M.adjointable) : ‖(amp o T).val‖ ≤ ‖T‖ := by
  have h := norm_ampOp_le o T
  exact h

variable (e) in
theorem lmulNorm (n : N) : ‖(lmul e n).val‖ ≤ ‖n‖ := by
  have h := norm_lmulOp_le e n
  exact h

def ampLinear : M.adjointable →ₗ[ℂ] ((H).V →L[ℂ] (H).V) :=
  (H).adjointable.val.toLinearMap.comp (amp o).toAlgHom.toLinearMap

theorem ampLinear_bound (T : M.adjointable) : ‖ampLinear o T‖ ≤ 1 * ‖T‖ := by
  have h := (ampNorm o T).trans_eq (one_mul ‖T‖).symm
  exact h

def ampCLM : M.adjointable →L[ℂ] ((H).V →L[ℂ] (H).V) :=
  (ampLinear o).mkContinuous 1 (ampLinear_bound o)

variable (e) in
def lmulLinear : N →ₗ[ℂ] ((H).V →L[ℂ] (H).V) :=
  let R := (lmul e).toNonUnitalAlgHom
  let f : N →ₗ[ℂ] (H).adjointable :=
    { toFun := R
      map_add' := R.map_add'
      map_smul' := R.map_smul' }
  (H).adjointable.val.toLinearMap.comp f

variable (e) in
theorem lmulLinear_bound (n : N) : ‖lmulLinear e n‖ ≤ 1 * ‖n‖ := by
  change ‖(lmul e n).val‖ ≤ 1 * ‖n‖
  simpa only [one_mul] using lmulNorm e n

variable (e) in
def lmulCLM : N →L[ℂ] ((H).V →L[ℂ] (H).V) :=
  (lmulLinear e).mkContinuous 1 (lmulLinear_bound e)

end Bost.KK.External.TensorModel
