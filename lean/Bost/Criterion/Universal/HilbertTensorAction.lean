module

public import Bost.Criterion.Universal.HilbertTensor
public import Bost.Criterion.Universal.StabilizationModule

@[expose] public noncomputable section

open scoped InnerProductSpace TensorProduct
open TensorProduct ContinuousLinearMap TopologicalSpace

namespace Bost.Criterion.Universal.HilbertTensor

open Analytic Statement KK

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {B : Type u} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] {α : IsometricAction 𝕜 G B}
  (V : GHilbertSpace 𝕜 G) (E : EquivariantHilbertModule.{w} α)


local notation "P" => pre (𝕜 := 𝕜) E.hilbert V.H
local notation "M" => hilb (𝕜 := 𝕜) E.hilbert V.H

def actionLin (g : G) : (P).X →ₗ[𝕜] (P).X :=
  TensorProduct.map (V.U g).toLinearMap
    (E.act g).toLinearEquiv.toLinearMap

theorem actionLin_tmul (g : G) (v : V.H) (b : E.hilbert.V) :
    actionLin V E g (v ⊗ₜ b) = V.U g v ⊗ₜ E.act g b := rfl

theorem actionLin_pair (g : G) (x y : (P).X) :
    (P).pair (actionLin V E g x) (actionLin V E g y) = α g ((P).pair x y) := by
  change pairSL (𝕜 := 𝕜) E.hilbert V.H _ _ = α g (pairSL (𝕜 := 𝕜) E.hilbert V.H x y)
  change V.H ⊗[𝕜] E.hilbert.V at x y
  induction x with
  | tmul v b =>
    induction y with
    | tmul w c =>
      rw [actionLin_tmul,actionLin_tmul,pairSL_tmul,pairSL_tmul,
        ContinuousLinearMap.inner_map_map_of_mem_unitary (V.isUnitary g),
        α.map_smul, E.act_inner]
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => rw [map_add, pairSL_add_left, pairSL_add_left, hx, hz,map_add]

theorem actionLin_norm_sq (g : G) (x : (P).X) :
    ‖(P).pair (actionLin V E g x) (actionLin V E g x)‖ ≤ 1^2 * ‖(P).pair x x‖ := by
  rw [actionLin_pair,α.norm_apply,one_pow,one_mul]

def actionCLM (g : G) : (M).V →L[𝕜] (M).V :=
  (P).extend P (actionLin V E g) 1 zero_le_one (actionLin_norm_sq V E g)

theorem actionCLM_embed (g : G) (x : (P).X) :
    actionCLM V E g ((P).embed x) = (P).embed (actionLin V E g x) :=
  (P).extend_embed (P) (actionLin V E g) 1 zero_le_one (actionLin_norm_sq V E g) x

theorem actionCLM_tmul (g : G) (v : V.H) (b : E.hilbert.V) :
    actionCLM V E g (tmul (𝕜 := 𝕜) E.hilbert V.H v b) = tmul (𝕜 := 𝕜) E.hilbert V.H (V.U g v) (E.act g b) := by
  rw [tmul_apply,actionCLM_embed,actionLin_tmul,tmul_apply]

theorem actionCLM_one : actionCLM V E 1 = 1 := by
  apply ext_tmul
  intro v b
  rw [actionCLM_tmul, map_one, E.act_one]
  rfl

theorem actionCLM_mul (g h : G) : actionCLM V E (g*h) = actionCLM V E g * actionCLM V E h := by
  apply ext_tmul
  intro v b
  rw [actionCLM_tmul, mul_apply_eq_comp, actionCLM_tmul, actionCLM_tmul,
    map_mul,mul_apply_eq_comp,E.act_mul]

theorem actionCLM_inner (g : G) (x y : (M).V) :
    (M).inner (actionCLM V E g x) (actionCLM V E g y) = α g ((M).inner x y) := by
  have hd : DenseRange (Prod.map (P).embed (P).embed) := (P).denseRange_embed.prodMap (P).denseRange_embed
  have hc : IsClosed {z : (M).V × (M).V |
      (M).inner (actionCLM V E g z.1) (actionCLM V E g z.2) = α g ((M).inner z.1 z.2)} :=
    isClosed_eq ((P).continuous_inner.comp (((actionCLM V E g).continuous.comp continuous_fst).prodMk
      ((actionCLM V E g).continuous.comp continuous_snd)))
      ((α.continuous g).comp (P).continuous_inner)
  refine isClosed_property hd hc (fun z => ?_) (x,y)
  change (M).inner (actionCLM V E g ((P).embed z.1)) (actionCLM V E g ((P).embed z.2)) =
      α g ((M).inner ((P).embed z.1) ((P).embed z.2))
  rw [actionCLM_embed,actionCLM_embed,(P).inner_embed,(P).inner_embed,actionLin_pair]

def actionIso (g : G) : (M).V ≃ₗᵢ[𝕜] (M).V where
  toLinearEquiv :=
    { (actionCLM V E g).toLinearMap with
      invFun := actionCLM V E g⁻¹
      left_inv x := by
        change (actionCLM V E g⁻¹ * actionCLM V E g) x = x
        rw [← actionCLM_mul,inv_mul_cancel,actionCLM_one]; rfl
      right_inv x := by
        change (actionCLM V E g * actionCLM V E g⁻¹) x = x
        rw [← actionCLM_mul,mul_inv_cancel,actionCLM_one]; rfl }
  norm_map' x := by
    change ‖actionCLM V E g x‖ = ‖x‖
    apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _)
    all_goals rw [← (M).inner_norm,← (M).inner_norm, actionCLM_inner, α.norm_apply]

abbrev equivariant : EquivariantHilbertModule α where
  hilbert := M
  act := actionIso V E
  act_one x := by change actionCLM V E 1 x=x; rw [actionCLM_one]; rfl
  act_mul g h x := by change actionCLM V E (g*h) x = _; rw [actionCLM_mul]; rfl
  act_right g x b := by
    have e : actionCLM V E g * (M).right b = (M).right (α g b) * actionCLM V E g := by
      apply ext_tmul
      intro v a
      simp only [mul_apply_eq_comp,right_tmul_eq,actionCLM_tmul,E.act_right]
    exact congrArg (fun (T : (M).V →L[𝕜] (M).V) => T x) e
  act_inner := actionCLM_inner V E

instance moduleSeparable [SeparableSpace E.hilbert.V] : SeparableSpace (equivariant V E).hilbert.V :=
  separableSpace (𝕜 := 𝕜) E.hilbert V.H

theorem act_tmul (g : G) (v : V.H) (y : E.hilbert.V) :
    (equivariant V E).act g (tmul E.hilbert V.H v y) = tmul E.hilbert V.H (V.U g v) (E.act g y) :=
  actionCLM_tmul V E g v y

theorem actionCLM_continuous [E.StronglyContinuous] (x : (M).V) : Continuous fun g => actionCLM V E g x := by
  have h (g : G) : Isometry (actionCLM V E g) := (actionIso V E g).isometry
  apply Universal.continuous_orbits_of_dense_span (actionCLM V E) h (dense_span_tmul E.hilbert V.H) _ x
  rintro _ ⟨⟨v,b⟩,rfl⟩
  exact ((tmul E.hilbert V.H).continuous₂.comp
    ((V.continuous v).prodMk (EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := E) b))).congr
      (fun g => (actionCLM_tmul V E g v b).symm)

instance moduleContinuous [E.StronglyContinuous] : (equivariant V E).StronglyContinuous :=
  ⟨actionCLM_continuous V E⟩

end Bost.Criterion.Universal.HilbertTensor
