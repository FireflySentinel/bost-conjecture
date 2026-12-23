module

public import Bost.KK.External.TensorAlgebraCore
public import OAI.Analysis.WeakInfiniteness.FaithfulRepresentation

@[expose] public noncomputable section

open OAI.WeakPureInfiniteness UniformSpace
open scoped TensorProduct ENNReal

namespace Bost.KK.External

universe u

section Compression

variable {H K : ComplexHilbert.{u}}

def leftTensorVector (x : H) : K →L[ℂ] Completion (H ⊗[ℂ] K) :=
  (Completion.toComplL : H ⊗[ℂ] K →L[ℂ] Completion (H ⊗[ℂ] K)).comp
    ((TensorProduct.mk ℂ H K x).mkContinuous ‖x‖ fun y => by
      change ‖x ⊗ₜ[ℂ] y‖ ≤ ‖x‖ * ‖y‖
      rw [TensorProduct.norm_tmul])

@[simp] theorem leftTensorVector_apply (x : H) (y : K) :
    leftTensorVector x y = (↑(x ⊗ₜ[ℂ] y) : Completion (H ⊗[ℂ] K)) := rfl

theorem norm_leftTensorVector_le (x : H) : ‖leftTensorVector (K := K) x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => by
    rw [leftTensorVector_apply, Completion.norm_coe, TensorProduct.norm_tmul]

def tensorCompression (x y : H) :
    (Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H ⊗[ℂ] K)) →L[ℂ] (K →L[ℂ] K) :=
  ((ContinuousLinearMap.compL ℂ K (Completion (H ⊗[ℂ] K)) K)
    (leftTensorVector (K := K) x).adjoint).comp
    ((ContinuousLinearMap.compL ℂ K (Completion (H ⊗[ℂ] K)) (Completion (H ⊗[ℂ] K))).flip
      (leftTensorVector y))

theorem norm_tensorCompression_apply_le (x y : H)
    (T : Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H ⊗[ℂ] K)) :
    ‖tensorCompression x y T‖ ≤ (‖x‖ * ‖y‖) * ‖T‖ := by
  change ‖(leftTensorVector (K := K) x).adjoint.comp (T.comp (leftTensorVector y))‖ ≤ _
  have h₁ := (leftTensorVector (K := K) x).adjoint.opNorm_comp_le (T.comp (leftTensorVector y))
  have h₂ := T.opNorm_comp_le (leftTensorVector y)
  have h₃ : ‖(leftTensorVector (K := K) x).adjoint‖ ≤ ‖x‖ := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact norm_leftTensorVector_le x
  calc
    _ ≤ ‖(leftTensorVector (K := K) x).adjoint‖ * ‖T.comp (leftTensorVector y)‖ := h₁
    _ ≤ ‖x‖ * (‖T‖ * ‖y‖) :=
      mul_le_mul h₃ (h₂.trans (mul_le_mul_of_nonneg_left (norm_leftTensorVector_le y) (norm_nonneg _)))
        (norm_nonneg (T.comp (leftTensorVector y))) (norm_nonneg x)
    _ = _ := by ring

theorem tensorCompression_elementary (x y : H) (S : H →L[ℂ] H) (T : K →L[ℂ] K) :
    tensorCompression x y (TensorProduct.mapL S T).completion = (inner ℂ x (S y)) • T := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  change inner ℂ w ((leftTensorVector (K := K) x).adjoint
    ((TensorProduct.mapL S T).completion (leftTensorVector (K := K) y v))) =
      inner ℂ w ((inner ℂ x (S y)) • T v)
  rw [ContinuousLinearMap.adjoint_inner_right, leftTensorVector_apply, leftTensorVector_apply,
    ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul, Completion.inner_coe,
    TensorProduct.inner_tmul, inner_smul_right]

end Compression

section Slice

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

def spatialComponentCLM (π : SpatialRepresentation A B) :
    MinimalTensor A B →L[ℂ] (π.space →L[ℂ] π.space) :=
  ({ toFun := fun z => z.val π
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : MinimalTensor A B →ₗ[ℂ] _).mkContinuous 1
    (fun z => by rw [one_mul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero z.val π)

theorem norm_spatialComponentCLM_apply_le (π : SpatialRepresentation A B) (z : MinimalTensor A B) :
    ‖spatialComponentCLM π z‖ ≤ ‖z‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero z.val π

theorem exists_compression_coefficient (H : ComplexHilbert.{u})
    (p : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (x y : H) (z : MinimalTensor A B)
    (hz : z ∈ Submodule.span ℂ (Set.range fun t : A × B => minimalElementary t.1 t.2)) :
    ∃ b : B, ∀ (K : ComplexHilbert.{u}) (q : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
      tensorCompression x y (spatialComponentCLM ⟨H,K,p,q⟩ z) = q b := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨a,b⟩,rfl⟩ := hz
    refine ⟨inner ℂ x (p a y) • b, fun K q => ?_⟩
    change tensorCompression x y (TensorProduct.mapL (p a) (q b)).completion = _
    rw [tensorCompression_elementary,map_smul]
  | zero =>
    exact ⟨0,fun _ q => by rw [map_zero,map_zero,map_zero]⟩
  | add z w _ _ hz hw =>
    obtain ⟨b,hb⟩ := hz
    obtain ⟨c,hc⟩ := hw
    exact ⟨b+c,fun K q => by rw [map_add,map_add,hb K q,hc K q,map_add]⟩
  | smul a z _ hz =>
    obtain ⟨b,hb⟩ := hz
    exact ⟨a • b, fun K q => by rw [map_smul,map_smul,hb K q,map_smul]⟩

theorem all_compressions_zero {H K : ComplexHilbert.{u}}
    (T : Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H ⊗[ℂ] K))
    (h : ∀ x y : H, tensorCompression x y T = 0) : T = 0 := by
  have ht (x y : H) (v w : K) :
      inner ℂ (↑(x ⊗ₜ[ℂ] v) : Completion (H ⊗[ℂ] K)) (T (↑(y ⊗ₜ[ℂ] w) : Completion (H ⊗[ℂ] K))) = 0 := by
    have hv := congrArg (fun S : K →L[ℂ] K => inner ℂ v (S w)) (h x y)
    change inner ℂ v ((leftTensorVector (K := K) x).adjoint (T (leftTensorVector (K := K) y w))) =
      inner ℂ v (0 : K) at hv
    rw [ContinuousLinearMap.adjoint_inner_right,leftTensorVector_apply,leftTensorVector_apply,inner_zero_right] at hv
    exact hv
  have ht' (v w : H ⊗[ℂ] K) : inner ℂ (v : Completion (H ⊗[ℂ] K))
      (T (w : Completion (H ⊗[ℂ] K))) = 0 := by
    induction v using TensorProduct.inductionOn with
    | tmul x ξ =>
      induction w using TensorProduct.inductionOn with
      | tmul y η => exact ht x y ξ η
      | add a b ha hb => simp [UniformSpace.Completion.coe_add, map_add, inner_add_right, ha, hb]
    | add a b ha hb => simp [UniformSpace.Completion.coe_add, inner_add_left, ha,hb]
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [zero_apply,inner_zero_right]
  induction v using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) continuous_const
  | ih v =>
    induction w using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_const
    | ih w => exact ht' v w

variable {X : Type*} {D : X → Type u} [∀ i, NonUnitalCStarAlgebra (D i)]
  (ev : ∀ i : X, B →⋆ₙₐ[ℂ] D i)
  (hnorm : ∀ b : B, ∀ C : ℝ, 0 ≤ C → (∀ i, ‖ev i b‖ ≤ C) → ‖b‖ ≤ C)

include hnorm in
theorem minimalMapBoth_jointly_injective_right
    (z : MinimalTensor A B)
    (hz : ∀ i, minimalMapBoth (NonUnitalStarAlgHom.id ℂ A) (ev i) z = 0) : z = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext π
  change z.val π = 0
  apply all_compressions_zero
  intro x y
  let c := ‖x‖ * ‖y‖
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hr : 0 < ε/(2*(c+1)) := div_pos hε (by dsimp [c]; positivity)
  let r := ε/(2*(c+1))
  obtain ⟨w,hw,hzw⟩ := Metric.mem_closure_iff.mp (dense_minimalElementary z) r hr
  have hzw' : ‖z-w‖ < r := by rwa [dist_eq_norm] at hzw
  obtain ⟨b,hb⟩ := exists_compression_coefficient π.left π.leftRep x y w hw
  have hsmall (i : X) : ‖ev i b‖ ≤ c*r := by
    obtain ⟨L,q,hq⟩ := exists_faithful_representation (D i)
    have hcomp := hb L (q.comp (ev i))
    have hcomp' :
        tensorCompression x y (spatialComponentCLM ⟨π.left,L,π.leftRep,q⟩
          (minimalMapBoth (NonUnitalStarAlgHom.id ℂ A) (ev i) (w-z))) = q (ev i b) := by
      rw [map_sub,hz i,sub_zero]
      exact hcomp
    rw [← NonUnitalStarAlgHom.norm_map q hq, ← hcomp']
    exact (norm_tensorCompression_apply_le _ _ _).trans
      (mul_le_mul_of_nonneg_left
        ((norm_spatialComponentCLM_apply_le _ _).trans
          ((NonUnitalStarAlgHom.norm_apply_le _ _).trans (by rw [norm_sub_rev]; exact hzw'.le)))
        (by positivity))
  have hnormb := hnorm b (c*r) (by dsimp [c,r]; positivity) hsmall
  have hπ := hb π.right π.rightRep
  have hbound : ‖tensorCompression x y (z.val π)‖ ≤ 2*c*r := by
    have hsplit : tensorCompression x y (z.val π) =
        tensorCompression x y (spatialComponentCLM π (z-w)) + π.rightRep b := by
      rw [map_sub,map_sub,hπ,sub_add_cancel]
      rfl
    rw [hsplit]
    calc
      _ ≤ ‖tensorCompression x y (spatialComponentCLM π (z-w))‖ + ‖π.rightRep b‖ := norm_add_le _ _
      _ ≤ c*r+c*r := add_le_add
        ((norm_tensorCompression_apply_le _ _ _).trans
          (mul_le_mul_of_nonneg_left ((norm_spatialComponentCLM_apply_le _ _).trans hzw'.le)
            (by positivity)))
        ((NonUnitalStarAlgHom.norm_apply_le _ _).trans hnormb)
      _ = _ := by ring
  refine hbound.trans ?_
  change 2*c*(ε/(2*(c+1))) ≤ 0+ε
  have hc : 0 ≤ c := by dsimp [c]; positivity
  rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity : 0 < 2*(c+1))]
  nlinarith

end Slice

end Bost.KK.External
