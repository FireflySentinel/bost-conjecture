module

public import Bost.KK.BottTensorFibre
public import Bost.KK.BottTensorDirect


@[expose] public section

noncomputable section

open TensorProduct ContinuousLinearMap Set
open scoped InnerProductSpace

namespace Bost.KK.BottTensor

open Analytic Statement RealCStar Criterion.Universal Fiber.PreHilbert

variable {𝕜 : Type} [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A]
  [NormedSpace 𝕜 A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [CompleteSpace A] [Fact (IsCStar 𝕜 A)]
  {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)]

local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := A)
local notation "N" => selfHilbertModule (𝕜 := 𝕜) (B := B)
local notation "P" => HilbertTensor.pre (𝕜 := 𝕜) M H
local notation "Q" => HilbertTensor.pre (𝕜 := 𝕜) N H
local notation "L" => HilbertTensor.hilb (𝕜 := 𝕜) M H
local notation "K" => HilbertTensor.hilb (𝕜 := 𝕜) N H

variable (f : A →⋆ₙₐ[𝕜] B)

def coeffMapRaw : H ⊗[𝕜] A →ₗ[𝕜] H ⊗[𝕜] B :=
  TensorProduct.map LinearMap.id ({toFun := f, map_add' := map_add f, map_smul' := map_smul f} : A →ₗ[𝕜] B)

omit [CompleteSpace H] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [CompleteSpace A] [Fact (IsCStar 𝕜 A)] [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem coeffMapRaw_tmul (v : H) (a : A) :
    coeffMapRaw H f (v ⊗ₜ a) = v ⊗ₜ f a := rfl

omit [CompleteSpace H] in
theorem coeffMapRaw_inner (x y : H ⊗[𝕜] A) :
    (Q).pair (coeffMapRaw H f x) (coeffMapRaw H f y) = f ((P).pair x y) := by
  induction x with
  | tmul v a =>
    induction y with
    | tmul w b =>
      rw [coeffMapRaw_tmul,coeffMapRaw_tmul,HilbertTensor.pairSL_tmul,HilbertTensor.pairSL_tmul,map_smul]
      change inner 𝕜 v w • (star (f a) * f b) = inner 𝕜 v w • f (star a * b)
      rw [map_mul,map_star]
    | add y y' hy hy' => simp only [map_add,hy,hy']
  | add x x' hx hx' =>
    rw [map_add (coeffMapRaw H f),(Q).pair_add_left,(P).pair_add_left,map_add f,hx,hx']

variable (hf : ∀ a, ‖f a‖ ≤ ‖a‖)

include hf in
omit [CompleteSpace H] in
theorem coeffMapRaw_norm (x : H ⊗[𝕜] A) :
    ‖(Q).pair (coeffMapRaw H f x) (coeffMapRaw H f x)‖ ≤ 1^2 * ‖(P).pair x x‖ := by
  rw [coeffMapRaw_inner,one_pow,one_mul]
  exact hf _

def coeffMap : (L).V →L[𝕜] (K).V :=
  (P).extendAcross (Q) (coeffMapRaw H f) 1 zero_le_one (coeffMapRaw_norm H f hf)

omit [CompleteSpace H] in
theorem coeffMap_tmul (v : H) (a : A) :
    coeffMap H f hf (HilbertTensor.tmul M H v a) = HilbertTensor.tmul N H v (f a) := by
  rw [coeffMap,HilbertTensor.tmul_apply,(P).extend_embedAcross,coeffMapRaw_tmul,HilbertTensor.tmul_apply]

omit [CompleteSpace H] in
theorem coeffMap_norm : ‖coeffMap H f hf‖ ≤ 1 := by
  rw [coeffMap]
  apply (P).norm_extend_leAcross

omit [CompleteSpace H] in
theorem coeffMap_inner (x y : (L).V) :
    (K).inner (coeffMap H f hf x) (coeffMap H f hf y) = f ((L).inner x y) := by
  let F := ({toFun := f, map_add' := map_add f, map_smul' := map_smul f} : A →ₗ[𝕜] B).mkContinuous 1 (fun a => by
    rw [one_mul]; exact hf a)
  have hcont : Continuous f := F.continuous
  have hl : Continuous (fun p : (L).V × (L).V => (K).inner (coeffMap H f hf p.1) (coeffMap H f hf p.2)) :=
    (K).continuous_pairing.comp (((coeffMap H f hf).continuous.comp continuous_fst).prodMk
      ((coeffMap H f hf).continuous.comp continuous_snd))
  have hr : Continuous (fun p : (L).V × (L).V => f ((L).inner p.1 p.2)) :=
    hcont.comp (L).continuous_pairing
  exact (P).denseRange_embed.induction_on₂ (isClosed_eq hl hr)
    (fun a b => by
      change (K).inner (coeffMap H f hf ((P).embed a)) (coeffMap H f hf ((P).embed b)) = f ((L).inner ((P).embed a) ((P).embed b))
      rw [coeffMap,(P).extend_embedAcross,(P).extend_embedAcross,(Q).inner_embed,(P).inner_embed,coeffMapRaw_inner]) x y

omit [CompleteSpace H] in
theorem ext_tmul_to {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {F G : (L).V →L[𝕜] V} (h : ∀ v a, F (HilbertTensor.tmul M H v a) = G (HilbertTensor.tmul M H v a)) :
    F = G := by
  apply (P).ext_embed
  intro x
  change H ⊗[𝕜] A at x
  induction x with
  | tmul v a => exact h v a
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

omit [CompleteSpace H] in
theorem coeffMap_right (x : (L).V) (a : A) :
    coeffMap H f hf ((L).right a x) = (K).right (f a) (coeffMap H f hf x) := by
  have he : (coeffMap H f hf).comp ((L).right a) = ((K).right (f a)).comp (coeffMap H f hf) := by
    apply ext_tmul_to H
    intro v n
    simp only [ContinuousLinearMap.comp_apply]
    change A at n
    have h := HilbertTensor.right_tmul_eq (𝕜 := 𝕜) M H a v n
    rw [h]
    change coeffMap H f hf (HilbertTensor.tmul M H v (n*a)) =
      (K).right (f a) (coeffMap H f hf (HilbertTensor.tmul M H v n))
    rw [coeffMap_tmul H f hf v (n*a),coeffMap_tmul H f hf v n,
      HilbertTensor.right_tmul_eq (𝕜 := 𝕜) N H (f a) v (f n)]
    change HilbertTensor.tmul N H v (f (n*a)) = HilbertTensor.tmul N H v (f n * f a)
    rw [map_mul]
  exact DFunLike.congr_fun he x

theorem coeffMap_scalarAmp (T : H →L[𝕜] H) (x : (L).V) :
    coeffMap H f hf ((scalarAmpCLM' H A M T).val x) =
      (scalarAmpCLM' H B N T).val (coeffMap H f hf x) := by
  have he : (coeffMap H f hf).comp (scalarAmpCLM' H A M T).val =
      (scalarAmpCLM' H B N T).val.comp (coeffMap H f hf) := by
    apply ext_tmul_to H
    intro v n
    simp only [ContinuousLinearMap.comp_apply]
    change A at n
    rw [scalarAmpCLM'_tmul H A M T v n,coeffMap_tmul H f hf (T v) n,
      coeffMap_tmul H f hf v n,scalarAmpCLM'_tmul H B N T v (f n)]
  exact DFunLike.congr_fun he x

end Bost.KK.BottTensor
