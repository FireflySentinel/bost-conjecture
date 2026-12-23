module

public import Bost.Criterion.Universal.HilbertTensorAction
public import Bost.Criterion.Universal.ModuleCorner

@[expose] public noncomputable section

open TensorProduct ContinuousLinearMap TopologicalSpace

namespace Bost.Criterion.Universal.ModuleEmbedding

open Analytic Statement KK.RealCStar

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    {X : KK.Obj.{u} 𝕜 G} {E N : EquivariantHilbertModule.{u} X.alg.action}
    (i : ModuleEmbedding E N) (V : GHilbertSpace 𝕜 G)

local instance hilbertTensorEmbeddingCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

local notation "P" => HilbertTensor.pre E.hilbert V.H
local notation "Q" => HilbertTensor.pre N.hilbert V.H
local notation "M" => HilbertTensor.equivariant V E
local notation "L" => HilbertTensor.equivariant V N

set_option backward.isDefEq.respectTransparency false

def tensorRawMap : (P).X →ₗ[𝕜] (Q).X := TensorProduct.map LinearMap.id i.map.toLinearMap

def tensorRawAdjoint : (Q).X →ₗ[𝕜] (P).X := TensorProduct.map LinearMap.id i.adjoint.toLinearMap

theorem tensorRawMap_tmul (v : V.H) (x : E.hilbert.V) :
    tensorRawMap i V (v ⊗ₜ x)=v ⊗ₜ i.map x := rfl

theorem tensorRawAdjoint_tmul (v : V.H) (x : N.hilbert.V) :
    tensorRawAdjoint i V (v ⊗ₜ x)=v ⊗ₜ i.adjoint x := rfl

theorem tensorRawAdjoint_pair (x : (P).X) (y : (Q).X) :
    (Q).pair (tensorRawMap i V x) y=(P).pair x (tensorRawAdjoint i V y) := by
  change V.H ⊗[𝕜] E.hilbert.V at x
  change V.H ⊗[𝕜] N.hilbert.V at y
  induction x with
  | tmul v x =>
    induction y with
    | tmul w y =>
      rw [tensorRawMap_tmul,tensorRawAdjoint_tmul]
      change @Inner.inner 𝕜 V.H _ v w • N.hilbert.inner (i.map x) y = @Inner.inner 𝕜 V.H _ v w • E.hilbert.inner x (i.adjoint y)
      rw [i.adjoint_inner]
    | add y z hy hz => rw [map_add,map_add,map_add,hy,hz]
  | add x z hx hz => rw [map_add,(Q).pair_add_left,(P).pair_add_left,hx,hz]

theorem tensorRawLeftInverse : Function.LeftInverse (tensorRawAdjoint i V) (tensorRawMap i V) := by
  intro x
  change V.H ⊗[𝕜] E.hilbert.V at x
  induction x with
  | tmul v x => rw [tensorRawMap_tmul,tensorRawAdjoint_tmul,i.left_inverse]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem tensorRawBound (x : (P).X) :
    ‖(Q).pair (tensorRawMap i V x) (tensorRawMap i V x)‖ ≤ 1^2*‖(P).pair x x‖ := by
  rw [tensorRawAdjoint_pair,tensorRawLeftInverse,one_pow,one_mul]

theorem tensorRawAdjointBound (y : (Q).X) :
    ‖(P).pair (tensorRawAdjoint i V y) (tensorRawAdjoint i V y)‖ ≤ 1^2*‖(Q).pair y y‖ := by
  let z := tensorRawMap i V (tensorRawAdjoint i V y)
  have hzy : (Q).pair z y=(P).pair (tensorRawAdjoint i V y) (tensorRawAdjoint i V y) :=
    tensorRawAdjoint_pair i V _ _
  have hyz : (Q).pair y z=(P).pair (tensorRawAdjoint i V y) (tensorRawAdjoint i V y) := by
    rw [← (Q).pair_star,hzy,(P).pair_star]
  have hzz : (Q).pair z z=(P).pair (tensorRawAdjoint i V y) (tensorRawAdjoint i V y) := by
    change (Q).pair (tensorRawMap i V (tensorRawAdjoint i V y))
      (tensorRawMap i V (tensorRawAdjoint i V y))=_
    rw [tensorRawAdjoint_pair,tensorRawLeftInverse]
  have he : (Q).pair (y-z) (y-z) =
      (Q).pair y y-(P).pair (tensorRawAdjoint i V y) (tensorRawAdjoint i V y) := by
    calc
      _ = (Q).pair y (y-z)-(Q).pair z (y-z) := by
        rw [← (Q).pair_star, map_sub,star_sub,(Q).pair_star,(Q).pair_star]
      _ = _ := by
        rw [map_sub,map_sub,hyz,hzy,hzz,sub_self,sub_zero]
  rw [one_pow,one_mul]
  exact IsPos.norm_le (Fact.out : IsCStar 𝕜 X.alg.carrier) ((P).pair_nonneg _) (he ▸ (Q).pair_nonneg _)

def tensorMap : (P).toModule.V →L[𝕜] (Q).toModule.V :=
  (P).extend Q (tensorRawMap i V) 1 zero_le_one (tensorRawBound i V)

def tensorAdjoint : (Q).toModule.V →L[𝕜] (P).toModule.V :=
  (Q).extend P (tensorRawAdjoint i V) 1 zero_le_one (tensorRawAdjointBound i V)

theorem tensorMap_tmul (v : V.H) (x : E.hilbert.V) :
    tensorMap i V (HilbertTensor.tmul E.hilbert V.H v x)=HilbertTensor.tmul N.hilbert V.H v (i.map x) := by
  change tensorMap i V ((P).embed (v ⊗ₜ x)) = (Q).embed (v ⊗ₜ i.map x)
  rw [tensorMap,(P).extend_embed,tensorRawMap_tmul]

theorem tensorAdjoint_tmul (v : V.H) (x : N.hilbert.V) :
    tensorAdjoint i V (HilbertTensor.tmul N.hilbert V.H v x)=HilbertTensor.tmul E.hilbert V.H v (i.adjoint x) := by
  change tensorAdjoint i V ((Q).embed (v ⊗ₜ x)) = (P).embed (v ⊗ₜ i.adjoint x)
  rw [tensorAdjoint,(Q).extend_embed,tensorRawAdjoint_tmul]

def tensorEmbedding : ModuleEmbedding (M) (L) where
  map := tensorMap i V
  adjoint := tensorAdjoint i V
  adjoint_inner := (P).inner_extend_adjoint Q (tensorRawMap i V) 1 zero_le_one _
    (tensorRawAdjoint i V) 1 zero_le_one _ (tensorRawAdjoint_pair i V)
  left_inverse x := by
    refine isClosed_property (P).denseRange_embed (isClosed_eq
      ((tensorAdjoint i V).continuous.comp (tensorMap i V).continuous) continuous_id) (fun z => ?_) x
    change tensorAdjoint i V (tensorMap i V ((P).embed z))=(P).embed z
    rw [tensorMap,tensorAdjoint,(P).extend_embed,(Q).extend_embed,tensorRawLeftInverse]
  equivariant g x := by
    refine closure_minimal (s := (Submodule.span 𝕜 (Set.range fun p : V.H × E.hilbert.V =>
      HilbertTensor.tmul E.hilbert V.H p.1 p.2) : Set (P).toModule.V)) ?_ (isClosed_eq
      ((tensorMap i V).continuous.comp ((M).act g).continuous)
      (((L).act g).continuous.comp (tensorMap i V).continuous)) (HilbertTensor.dense_span_tmul E.hilbert V.H x)
    intro z hz
    change tensorMap i V ((M).act g z)=(L).act g (tensorMap i V z)
    induction hz using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨⟨v,a⟩,rfl⟩
      rw [HilbertTensor.act_tmul,tensorMap_tmul,tensorMap_tmul,HilbertTensor.act_tmul,i.equivariant]
    | zero => simp only [map_zero]
    | add _ _ _ _ ha hb => simp only [map_add,ha,hb]
    | smul _ _ _ ha => simp only [map_smul,ha]

end Bost.Criterion.Universal.ModuleEmbedding
