module

public import Bost.Criterion.Universal.StabilizationModule
public import Bost.Criterion.Universal.ModuleCorner
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public noncomputable section

open TensorProduct ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace

namespace Bost.Criterion.Universal.StabilizationEmbedding

open Analytic Statement KK.RealCStar

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    (X : KK.Obj.{u} 𝕜 G)
    (V W : GHilbertSpace 𝕜 G) (i : V.H →ₗᵢ[𝕜] W.H)
    (hi : ∀ g x, i (V.U g x)=W.U g (i x))


local notation "P" => pre (𝕜 := 𝕜) X.alg.carrier V.H
local notation "Q" => pre (𝕜 := 𝕜) X.alg.carrier W.H
local notation "M" => stabilizationModule V X
local notation "L" => stabilizationModule W X
local notation "adj" => i.toContinuousLinearMap.adjoint

set_option backward.isDefEq.respectTransparency false

def tensorRawMap : (P).X →ₗ[𝕜] (Q).X := TensorProduct.map i.toLinearMap LinearMap.id

def tensorRawAdjoint : (Q).X →ₗ[𝕜] (P).X := TensorProduct.map (adj).toLinearMap LinearMap.id

theorem tensorRawMap_tmul (v : V.H) (x : X.alg.carrier) :
    tensorRawMap X V W i (v ⊗ₜ x)=i v ⊗ₜ x := rfl

theorem tensorRawAdjoint_tmul (v : W.H) (x : X.alg.carrier) :
    tensorRawAdjoint X V W i (v ⊗ₜ x)=(adj) v ⊗ₜ x := rfl

theorem tensorRawAdjoint_pair (x : (P).X) (y : (Q).X) :
    (Q).pair (tensorRawMap X V W i x) y=(P).pair x (tensorRawAdjoint X V W i y) := by
  change V.H ⊗[𝕜] X.alg.carrier at x
  change W.H ⊗[𝕜] X.alg.carrier at y
  induction x with
  | tmul v x =>
    induction y with
    | tmul w y =>
      rw [tensorRawMap_tmul,tensorRawAdjoint_tmul]
      change @Inner.inner 𝕜 W.H _ (i v) w • (star x * y) = @Inner.inner 𝕜 V.H _ v ((adj) w) • (star x * y)
      rw [ContinuousLinearMap.adjoint_inner_right]
      rfl
    | add y z hy hz => rw [map_add,map_add,map_add,hy,hz]
  | add x z hx hz => rw [map_add,(Q).pair_add_left,(P).pair_add_left,hx,hz]

theorem tensorRawLeftInverse : Function.LeftInverse (tensorRawAdjoint X V W i) (tensorRawMap X V W i) := by
  intro x
  change V.H ⊗[𝕜] X.alg.carrier at x
  induction x with
  | tmul v x =>
    rw [tensorRawMap_tmul,tensorRawAdjoint_tmul]
    have h : (adj) (i v)=v := by
      have he := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self i.toContinuousLinearMap).mp i.norm_map
      exact DFunLike.congr_fun he v
    rw [h]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem tensorRawBound (x : (P).X) :
    ‖(Q).pair (tensorRawMap X V W i x) (tensorRawMap X V W i x)‖ ≤ 1^2*‖(P).pair x x‖ := by
  rw [tensorRawAdjoint_pair,tensorRawLeftInverse,one_pow,one_mul]

theorem tensorRawAdjointBound (y : (Q).X) :
    ‖(P).pair (tensorRawAdjoint X V W i y) (tensorRawAdjoint X V W i y)‖ ≤ 1^2*‖(Q).pair y y‖ := by
  let z := tensorRawMap X V W i (tensorRawAdjoint X V W i y)
  have hzy : (Q).pair z y=(P).pair (tensorRawAdjoint X V W i y) (tensorRawAdjoint X V W i y) :=
    tensorRawAdjoint_pair X V W i _ _
  have hyz : (Q).pair y z=(P).pair (tensorRawAdjoint X V W i y) (tensorRawAdjoint X V W i y) := by
    rw [← (Q).pair_star,hzy,(P).pair_star]
  have hzz : (Q).pair z z=(P).pair (tensorRawAdjoint X V W i y) (tensorRawAdjoint X V W i y) := by
    change (Q).pair (tensorRawMap X V W i (tensorRawAdjoint X V W i y))
      (tensorRawMap X V W i (tensorRawAdjoint X V W i y))=_
    rw [tensorRawAdjoint_pair,tensorRawLeftInverse]
  have he : (Q).pair (y-z) (y-z) =
      (Q).pair y y-(P).pair (tensorRawAdjoint X V W i y) (tensorRawAdjoint X V W i y) := by
    calc
      _ = (Q).pair y (y-z)-(Q).pair z (y-z) := by
        rw [← (Q).pair_star, map_sub,star_sub,(Q).pair_star,(Q).pair_star]
      _ = _ := by
        rw [map_sub,map_sub,hyz,hzy,hzz,sub_self,sub_zero]
  rw [one_pow,one_mul]
  exact IsPos.norm_le (Fact.out : IsCStar 𝕜 X.alg.carrier) ((P).pair_nonneg _) (he ▸ (Q).pair_nonneg _)

def tensorMap : (P).toModule.V →L[𝕜] (Q).toModule.V :=
  (P).extend Q (tensorRawMap X V W i) 1 zero_le_one (tensorRawBound X V W i)

def tensorAdjoint : (Q).toModule.V →L[𝕜] (P).toModule.V :=
  (Q).extend P (tensorRawAdjoint X V W i) 1 zero_le_one (tensorRawAdjointBound X V W i)

theorem tensorMap_tmul (v : V.H) (x : X.alg.carrier) :
    tensorMap X V W i (tmul (𝕜 := 𝕜) X.alg.carrier V.H v x)=tmul (𝕜 := 𝕜) X.alg.carrier W.H (i v) x := by
  change tensorMap X V W i ((P).embed (v ⊗ₜ x)) = (Q).embed (i v ⊗ₜ x)
  rw [tensorMap,(P).extend_embed,tensorRawMap_tmul]

theorem tensorAdjoint_tmul (v : W.H) (x : X.alg.carrier) :
    tensorAdjoint X V W i (tmul (𝕜 := 𝕜) X.alg.carrier W.H v x)=tmul (𝕜 := 𝕜) X.alg.carrier V.H ((adj) v) x := by
  change tensorAdjoint X V W i ((Q).embed (v ⊗ₜ x)) = (P).embed ((adj) v ⊗ₜ x)
  rw [tensorAdjoint,(Q).extend_embed,tensorRawAdjoint_tmul]

private theorem stabilizationAct_tmul (U : GHilbertSpace 𝕜 G) (g : G)
    (v : U.H) (a : X.alg.carrier) :
    (stabilizationModule U X).act g (tmul (𝕜 := 𝕜) X.alg.carrier U.H v a) =
      tmul (𝕜 := 𝕜) X.alg.carrier U.H (U.U g v) (X.alg.action g a) :=
  actionCLM_tmul U X g v a

def tensorEmbedding : ModuleEmbedding (M) (L) where
  map := tensorMap X V W i
  adjoint := tensorAdjoint X V W i
  adjoint_inner := (P).inner_extend_adjoint Q (tensorRawMap X V W i) 1 zero_le_one _
    (tensorRawAdjoint X V W i) 1 zero_le_one _ (tensorRawAdjoint_pair X V W i)
  left_inverse x := by
    refine isClosed_property (P).denseRange_embed (isClosed_eq
      ((tensorAdjoint X V W i).continuous.comp (tensorMap X V W i).continuous) continuous_id) (fun z => ?_) x
    change tensorAdjoint X V W i (tensorMap X V W i ((P).embed z))=(P).embed z
    rw [tensorMap,tensorAdjoint,(P).extend_embed,(Q).extend_embed,tensorRawLeftInverse]
  equivariant g x := by
    refine closure_minimal (s := (Submodule.span 𝕜 (Set.range fun p : V.H × X.alg.carrier =>
      tmul (𝕜 := 𝕜) X.alg.carrier V.H p.1 p.2) : Set (P).toModule.V)) ?_ (isClosed_eq
      ((tensorMap X V W i).continuous.comp ((M).act g).continuous)
      (((L).act g).continuous.comp (tensorMap X V W i).continuous)) (dense_span_tmul (𝕜 := 𝕜) X.alg.carrier V.H x)
    intro z hz
    change tensorMap X V W i ((M).act g z)=(L).act g (tensorMap X V W i z)
    induction hz using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨⟨v,a⟩,rfl⟩
      rw [stabilizationAct_tmul,tensorMap_tmul,tensorMap_tmul,stabilizationAct_tmul,hi]
    | zero => simp only [map_zero]
    | add _ _ _ _ ha hb => simp only [map_add,ha,hb]
    | smul _ _ _ ha => simp only [map_smul,ha]

end Bost.Criterion.Universal.StabilizationEmbedding
