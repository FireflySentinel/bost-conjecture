module

public import Bost.KK.BottTensorAmp

@[expose] public noncomputable section

open TensorProduct ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace

namespace Bost.KK.BottTensor

open Analytic Statement RealCStar Fiber.PreHilbert Criterion.Universal

universe u v w
variable {𝕜 : Type} [RCLike 𝕜]
  (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (K : Type v) [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  (N : Type w) [NonUnitalNormedRing N] [StarRing N] [CStarRing N]
  [NormedSpace 𝕜 N] [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N]
  [CompleteSpace N] [Fact (IsCStar 𝕜 N)] (M : HilbertModule 𝕜 N)

local notation "P" => HilbertTensor.pre M H
local notation "Q" => HilbertTensor.pre M K
local notation "L" => HilbertTensor.hilb M H
local notation "L'" => HilbertTensor.hilb M K

set_option backward.isDefEq.respectTransparency false

def mixedRaw (T : H →L[𝕜] K) : H ⊗[𝕜] M.V →ₗ[𝕜] K ⊗[𝕜] M.V :=
  TensorProduct.map T.toLinearMap LinearMap.id

omit [CompleteSpace H] [CompleteSpace K] [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N]
  [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem mixedRaw_tmul (T : H →L[𝕜] K) (v : H) (x : M.V) :
    mixedRaw H K N M T (v ⊗ₜ x)=T v ⊗ₜ x := rfl

theorem mixedRaw_pair (T : H →L[𝕜] K) (x : H ⊗[𝕜] M.V) (y : K ⊗[𝕜] M.V) :
    (Q).pair (mixedRaw H K N M T x) y=(P).pair x (mixedRaw K H N M T.adjoint y) := by
  change HilbertTensor.pairSL M K (mixedRaw H K N M T x) y =
    HilbertTensor.pairSL M H x (mixedRaw K H N M T.adjoint y)
  induction x with
  | tmul v n =>
    induction y with
    | tmul w m =>
      rw [mixedRaw_tmul,mixedRaw_tmul,HilbertTensor.pairSL_tmul,HilbertTensor.pairSL_tmul]
      exact congrArg (fun a : 𝕜 => a • M.inner n m) (ContinuousLinearMap.adjoint_inner_right T v w).symm
    | add y y' hy hy' => simp only [map_add,hy,hy']
  | add x x' hx hx' => rw [map_add (mixedRaw H K N M T),HilbertTensor.pairSL_add_left,
      HilbertTensor.pairSL_add_left,hx,hx']

omit [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem mixedRaw_square (T : H →L[𝕜] K) (x : H ⊗[𝕜] M.V) :
    mixedRaw K H N M T.adjoint (mixedRaw H K N M T x) =
      scalarAlgCLM H N M (T.adjoint.comp T) x := by
  induction x with
  | tmul v n => rw [mixedRaw_tmul,mixedRaw_tmul,scalarAlgCLM_tmul]; rfl
  | add x y hx hy => simp only [map_add,hx,hy]

theorem scalarAmpCLM'_embed (S : H →L[𝕜] H) (x : H ⊗[𝕜] M.V) :
    (scalarAmpCLM' H N M S).val ((P).embed x)=(P).embed (scalarAlgCLM H N M S x) :=
  (P).mapCLMReal_embed (scalarAlgCLM H N M) (scalarAlgCLM_adjoint H N M) (CLM_factor H) S x

theorem mixedRaw_bound (T : H →L[𝕜] K) (x : H ⊗[𝕜] M.V) :
    ‖(Q).pair (mixedRaw H K N M T x) (mixedRaw H K N M T x)‖ ≤ ‖T‖^2*‖(P).pair x x‖ := by
  let S := T.adjoint.comp T
  let A := scalarAmpCLM' H N M S
  let z := (P).embed x
  have hnorm : ‖A.val‖ ≤ ‖S‖ := scalarAmpCLM'_norm_le H N M S
  have h : (Q).pair (mixedRaw H K N M T x) (mixedRaw H K N M T x)=(L).inner z (A.val z) := by
    rw [mixedRaw_pair,mixedRaw_square]
    change (P).pair x (scalarAlgCLM H N M S x) = (P).toModule.inner ((P).embed x) _
    rw [show A.val ((P).embed x)=(P).embed (scalarAlgCLM H N M S x) from scalarAmpCLM'_embed H N M S x,
      (P).inner_embed]
  rw [h]
  calc
    _ ≤ ‖z‖ * ‖A.val z‖ := (L).inner_bound _ _
    _ ≤ ‖z‖ * (‖S‖ * ‖z‖) := mul_le_mul_of_nonneg_left
      ((A.val.le_opNorm z).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))) (norm_nonneg _)
    _ = ‖T‖^2*‖(P).pair x x‖ := by
      rw [show ‖S‖ = ‖T‖^2 by change ‖T.adjoint.comp T‖ = ‖T‖^2; rw [ContinuousLinearMap.norm_adjoint_comp_self,pow_two],← (P).norm_embed_sq]
      change ‖z‖*(‖T‖^2*‖z‖)=‖T‖^2*‖z‖^2
      ring

def mixedAmp (T : H →L[𝕜] K) : (L).V →L[𝕜] (L').V :=
  (P).extend (Q) (mixedRaw H K N M T) ‖T‖ (norm_nonneg _) (mixedRaw_bound H K N M T)

theorem mixedAmp_tmul (T : H →L[𝕜] K) (v : H) (x : M.V) :
    mixedAmp H K N M T (HilbertTensor.tmul M H v x)=HilbertTensor.tmul M K (T v) x :=
  (P).extend_embed (Q) (mixedRaw H K N M T) ‖T‖ (norm_nonneg _) (mixedRaw_bound H K N M T) (v ⊗ₜ x)

theorem mixedAmp_norm_le (T : H →L[𝕜] K) : ‖mixedAmp H K N M T‖ ≤ ‖T‖ :=
  (P).norm_extend_le (Q) (mixedRaw H K N M T) ‖T‖ (norm_nonneg _) (mixedRaw_bound H K N M T)

theorem mixedAmp_adjoint (T : H →L[𝕜] K) (x : (L).V) (y : (L').V) :
    (L').inner (mixedAmp H K N M T x) y = (L).inner x (mixedAmp K H N M T.adjoint y) :=
  (P).inner_extend_adjoint (Q) (mixedRaw H K N M T) ‖T‖ (norm_nonneg _) (mixedRaw_bound H K N M T)
    (mixedRaw K H N M T.adjoint) ‖T.adjoint‖ (norm_nonneg _) (mixedRaw_bound K H N M T.adjoint)
    (mixedRaw_pair H K N M T) x y

omit [CompleteSpace H] [CompleteSpace K] in
theorem mixedAmp_ext {F G : (L).V →L[𝕜] (L').V}
    (h : ∀ v x, F (HilbertTensor.tmul M H v x)=G (HilbertTensor.tmul M H v x)) : F=G :=
  (P).ext_embed fun (x : H ⊗[𝕜] M.V) => by
    induction x with
    | tmul v n => exact h v n
    | add x y hx hy => simp only [map_add,hx,hy]

def mixedAmpCLM : (H →L[𝕜] K) →L[𝕜] ((L).V →L[𝕜] (L').V) :=
  ({toFun := mixedAmp H K N M
    map_add' T S := by
      apply mixedAmp_ext H K N M
      intro v x
      simp only [mixedAmp_tmul,add_apply,map_add]
    map_smul' r T := by
      apply mixedAmp_ext H K N M
      intro v x
      simp only [mixedAmp_tmul,smul_apply,map_smul]
      rfl} : (H →L[𝕜] K) →ₗ[𝕜] _).mkContinuous 1
      (fun T => by rw [one_mul]; exact mixedAmp_norm_le H K N M T)

theorem mixedAmp_same (T : H →L[𝕜] H) :
    mixedAmp H H N M T=(scalarAmpCLM' H N M T).val := by
  apply mixedAmp_ext H H N M
  intro v x
  rw [mixedAmp_tmul,scalarAmpCLM'_tmul]

theorem mixedAmp_comp_right (T : H →L[𝕜] K) (S : H →L[𝕜] H) :
    (mixedAmp H K N M T).comp (scalarAmpCLM' H N M S).val=mixedAmp H K N M (T.comp S) := by
  apply mixedAmp_ext H K N M
  intro v x
  rw [comp_apply,scalarAmpCLM'_tmul,mixedAmp_tmul,mixedAmp_tmul]
  rfl

theorem mixedAmp_comp_left (T : H →L[𝕜] K) (S : K →L[𝕜] K) :
    (scalarAmpCLM' K N M S).val.comp (mixedAmp H K N M T)=mixedAmp H K N M (S.comp T) := by
  apply mixedAmp_ext H K N M
  intro v x
  rw [comp_apply,mixedAmp_tmul,scalarAmpCLM'_tmul,mixedAmp_tmul]
  rfl

theorem mixedAmp_comp_coeffAmp (T : H →L[𝕜] K) (S : M.adjointable) :
    (mixedAmp H K N M T).comp (coeffAmp H N M S).val =
      (coeffAmp K N M S).val.comp (mixedAmp H K N M T) := by
  apply mixedAmp_ext H K N M
  intro v x
  rw [comp_apply,comp_apply,coeffAmp_tmul,mixedAmp_tmul,mixedAmp_tmul,coeffAmp_tmul]

end Bost.KK.BottTensor
