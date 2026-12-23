module

public import Bost.Criterion.Universal.ScalarTensor
public import Bost.Criterion.Universal.CompactAlgebra
public import Bost.Criterion.Diagonal

@[expose] public noncomputable section

open scoped InnerProductSpace TensorProduct
open TensorProduct ContinuousLinearMap TopologicalSpace

namespace Bost.Criterion

open KK Analytic Statement

universe u v

structure GHilbertSpace (𝕜 : Type) [RCLike 𝕜] (G : Type v) [Group G] [TopologicalSpace G] where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace 𝕜 H]
  [complete : CompleteSpace H]
  [separable : SeparableSpace H]
  U : G →* (H →L[𝕜] H)
  isUnitary : ∀ g, U g ∈ unitary (H →L[𝕜] H)
  continuous : ∀ ξ, Continuous fun g => U g ξ
  unit : H
  norm_unit : ‖unit‖ = 1

attribute [instance] GHilbertSpace.normed GHilbertSpace.inner GHilbertSpace.complete
  GHilbertSpace.separable

namespace Universal

set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G)

instance coefficientCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

local notation "B" => X.alg.carrier
local notation "P" => pre (𝕜 := 𝕜) B V.H
local notation "M" => hilb (𝕜 := 𝕜) B V.H

def actionLin (g : G) : (P).X →ₗ[𝕜] (P).X :=
  TensorProduct.map (V.U g).toLinearMap
    { toFun := X.alg.action g
      map_add' := map_add (X.alg.action g)
      map_smul' := X.alg.action.map_smul g }

theorem actionLin_tmul (g : G) (v : V.H) (b : B) :
    actionLin V X g (v ⊗ₜ b) = V.U g v ⊗ₜ X.alg.action g b := rfl

theorem actionLin_pair (g : G) (x y : (P).X) :
    (P).pair (actionLin V X g x) (actionLin V X g y) = X.alg.action g ((P).pair x y) := by
  change pairSL (𝕜 := 𝕜) B V.H _ _ = X.alg.action g (pairSL (𝕜 := 𝕜) B V.H x y)
  change V.H ⊗[𝕜] B at x y
  induction x with
  | tmul v b =>
    induction y with
    | tmul w c =>
      rw [actionLin_tmul,actionLin_tmul,pairSL_tmul,pairSL_tmul,
        ContinuousLinearMap.inner_map_map_of_mem_unitary (V.isUnitary g),
        X.alg.action.map_smul, map_mul,IsometricAction.PreservesStar.map_star]
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => rw [map_add, pairSL_add_left, pairSL_add_left, hx, hz,map_add]

theorem actionLin_norm_sq (g : G) (x : (P).X) :
    ‖(P).pair (actionLin V X g x) (actionLin V X g x)‖ ≤ 1^2 * ‖(P).pair x x‖ := by
  rw [actionLin_pair,X.alg.action.norm_apply,one_pow,one_mul]

def actionCLM (g : G) : (M).V →L[𝕜] (M).V :=
  (P).extend P (actionLin V X g) 1 zero_le_one (actionLin_norm_sq V X g)

theorem actionCLM_embed (g : G) (x : (P).X) :
    actionCLM V X g ((P).embed x) = (P).embed (actionLin V X g x) :=
  (P).extend_embed (P) (actionLin V X g) 1 zero_le_one (actionLin_norm_sq V X g) x

theorem actionCLM_tmul (g : G) (v : V.H) (b : B) :
    actionCLM V X g (tmul (𝕜 := 𝕜) B V.H v b) = tmul (𝕜 := 𝕜) B V.H (V.U g v) (X.alg.action g b) := by
  rw [tmul_apply,actionCLM_embed,actionLin_tmul,tmul_apply]

theorem actionCLM_one : actionCLM V X 1 = 1 := by
  apply ext_tmul
  intro v b
  rw [actionCLM_tmul, map_one, X.alg.action.one_apply]
  rfl

theorem actionCLM_mul (g h : G) : actionCLM V X (g*h) = actionCLM V X g * actionCLM V X h := by
  apply ext_tmul
  intro v b
  rw [actionCLM_tmul, mul_apply_eq_comp, actionCLM_tmul, actionCLM_tmul,
    map_mul,mul_apply_eq_comp,X.alg.action.mul_apply]

theorem actionCLM_inner (g : G) (x y : (M).V) :
    (M).inner (actionCLM V X g x) (actionCLM V X g y) = X.alg.action g ((M).inner x y) := by
  have hd : DenseRange (Prod.map (P).embed (P).embed) := (P).denseRange_embed.prodMap (P).denseRange_embed
  have hc : IsClosed {z : (M).V × (M).V |
      (M).inner (actionCLM V X g z.1) (actionCLM V X g z.2) = X.alg.action g ((M).inner z.1 z.2)} :=
    isClosed_eq ((P).continuous_inner.comp (((actionCLM V X g).continuous.comp continuous_fst).prodMk
      ((actionCLM V X g).continuous.comp continuous_snd)))
      ((X.alg.action.continuous g).comp (P).continuous_inner)
  refine isClosed_property hd hc (fun z => ?_) (x,y)
  change (M).inner (actionCLM V X g ((P).embed z.1)) (actionCLM V X g ((P).embed z.2)) =
      X.alg.action g ((M).inner ((P).embed z.1) ((P).embed z.2))
  rw [actionCLM_embed,actionCLM_embed,(P).inner_embed,(P).inner_embed,actionLin_pair]

def actionIso (g : G) : (M).V ≃ₗᵢ[𝕜] (M).V where
  toLinearEquiv :=
    { (actionCLM V X g).toLinearMap with
      invFun := actionCLM V X g⁻¹
      left_inv x := by
        change (actionCLM V X g⁻¹ * actionCLM V X g) x = x
        rw [← actionCLM_mul,inv_mul_cancel,actionCLM_one]; rfl
      right_inv x := by
        change (actionCLM V X g * actionCLM V X g⁻¹) x = x
        rw [← actionCLM_mul,mul_inv_cancel,actionCLM_one]; rfl }
  norm_map' x := by
    change ‖actionCLM V X g x‖ = ‖x‖
    apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _)
    all_goals rw [← (M).inner_norm,← (M).inner_norm, actionCLM_inner, X.alg.action.norm_apply]

abbrev stabilizationModule : EquivariantHilbertModule X.alg.action where
  hilbert := M
  act := actionIso V X
  act_one x := by change actionCLM V X 1 x=x; rw [actionCLM_one]; rfl
  act_mul g h x := by change actionCLM V X (g*h) x = _; rw [actionCLM_mul]; rfl
  act_right g x b := by
    have e : actionCLM V X g * (M).right b = (M).right (X.alg.action g b) * actionCLM V X g := by
      apply ext_tmul
      intro v a
      simp only [mul_apply_eq_comp,right_tmul_eq,actionCLM_tmul,map_mul]
    exact congrArg (fun (T : (M).V →L[𝕜] (M).V) => T x) e
  act_inner := actionCLM_inner V X

instance moduleSeparable : SeparableSpace (stabilizationModule V X).hilbert.V :=
  separableSpace (𝕜 := 𝕜) B V.H

theorem module_countablyGenerated : (stabilizationModule V X).hilbert.CountablyGenerated := by
  let x := denseSeq ((M).V)
  let S := Submodule.span 𝕜 {z : (M).V | ∃ (n : ℕ) (b : B), (M).right b (x n) = z}
  have hright (b : B) (v : (M).V) : (M).right b v ∈ S.topologicalClosure := by
    change (M).right b v ∈ (S.topologicalClosure : Set (M).V)
    rw [Submodule.topologicalClosure_coe]
    exact map_mem_closure (f := (M).right b) ((M).right b).continuous (denseRange_denseSeq _ v)
      (fun _ h => by
        rcases h with ⟨n,rfl⟩
        exact Submodule.subset_span ⟨n,b,rfl⟩)
  have htmul (v : V.H) (b : B) : tmul (𝕜 := 𝕜) B V.H v b ∈ S.topologicalClosure := by
    let L := tmul (𝕜 := 𝕜) B V.H v
    have hspan : Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * star p.2) ≤
        S.topologicalClosure.comap L.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨a,c⟩,rfl⟩
      change L (a*star c) ∈ S.topologicalClosure
      rw [show L (a*star c) = (M).right (star c) (L a) from (right_tmul_eq _ _ _ _ _).symm]
      exact hright _ _
    exact closure_minimal (fun a ha => hspan ha)
      ((Submodule.isClosed_topologicalClosure S).preimage L.continuous)
      (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 b)
  refine ⟨x,fun v => ?_⟩
  change v ∈ closure (S : Set (M).V)
  rw [← Submodule.topologicalClosure_coe]
  apply closure_minimal (t := (S.topologicalClosure : Set (M).V))
    (s := (Submodule.span 𝕜 (Set.range fun p : V.H × B => tmul (𝕜 := 𝕜) B V.H p.1 p.2) : Set (M).V))
    _ (Submodule.isClosed_topologicalClosure S) ((dense_span_tmul (𝕜 := 𝕜) B V.H) v)
  exact Submodule.span_le.mpr (by rintro _ ⟨⟨v,b⟩,rfl⟩; exact htmul v b)

theorem continuous_orbits_of_dense_span {H W : Type*} [TopologicalSpace H] [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] (U : H → W →L[𝕜] W) (hU : ∀ h, Isometry (U h)) {s : Set W}
    (hs : Dense (Submodule.span 𝕜 s : Set W)) (hc : ∀ x ∈ s, Continuous fun h => U h x) (v : W) :
    Continuous fun h => U h v := by
  have h₁ (y : W) (hy : y ∈ Submodule.span 𝕜 s) : Continuous fun g => U g y := by
    induction hy using Submodule.span_induction with
    | mem y hy => exact hc y hy
    | zero => simpa only [map_zero] using (continuous_const : Continuous fun _ : H => (0 : W))
    | add y z _ _ hy hz => exact (hy.add hz).congr (fun g => (map_add (U g) y z).symm)
    | smul r y _ hy => exact (hy.const_smul r).congr (fun g => (map_smul (U g) r y).symm)
  have h := continuous_prod_of_dense_continuous_lipschitzWith'
    (fun p : H × W => U p.1 p.2) 1 hs (fun g => (hU g).lipschitzWith) h₁
  exact h.comp (continuous_id.prodMk continuous_const)

theorem actionCLM_continuous (x : (M).V) : Continuous fun g => actionCLM V X g x := by
  have h (g : G) : Isometry (actionCLM V X g) := (actionIso V X g).isometry
  apply continuous_orbits_of_dense_span (actionCLM V X) h (dense_span_tmul (𝕜 := 𝕜) B V.H) _ x
  rintro _ ⟨⟨v,b⟩,rfl⟩
  exact ((tmul (𝕜 := 𝕜) B V.H).continuous₂.comp
    ((V.continuous v).prodMk (IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) b))).congr
      (fun g => (actionCLM_tmul V X g v b).symm)

instance moduleContinuous : (stabilizationModule V X).StronglyContinuous := ⟨actionCLM_continuous V X⟩

end Universal
end Bost.Criterion
