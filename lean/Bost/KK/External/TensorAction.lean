module

public import Bost.KK.External.TensorModel
public import Bost.LocallyCompact.NormContinuousEndomorphisms
public import Bost.LocallyCompact.KasparovUnitization

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness ContinuousLinearMap TopologicalSpace

namespace Bost.KK.External.TensorModel

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  {B N L₀ : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra L₀]
  {β : IsometricAction ℂ G B} [β.PreservesStar]
  {E : EquivariantHilbertModule.{u} β} (ν : IsometricAction ℂ G N) [ν.PreservesStar]
  {δ : IsometricAction ℂ G L₀} [δ.PreservesStar]
  {e : ModuleEmbedding (N := N) (L₀ := L₀) E.hilbert}

structure EquivariantEmbedding (e : ModuleEmbedding (N := N) (L₀ := L₀) E.hilbert)
    (δ : IsometricAction ℂ G L₀) where
  vec_equivariant : ∀ g x, δ g (e.vec x) = e.vec (E.act g x)
  coeff_equivariant : ∀ g b, δ g (e.coeff b) = e.coeff (β g b)

variable (a : EquivariantEmbedding e δ)

local notation "M" => E.hilbert
local notation "R" => MinimalTensor L₀ N
local notation "W" => vectors e
local notation "H" => hilb e


abbrev ambientAction := minimalAction δ ν

include a

omit [β.PreservesStar] in
omit [TopologicalSpace G] in
theorem ambientAction_tmul (g : G) (v : (M).V) (n : N) :
    ambientAction (δ := δ) ν g (tmul e v n).val = (tmul e (E.act g v) (ν g n)).val := by
  rw [ambientAction,tmul_val,tmul_val,minimalAction_elementary,a.vec_equivariant]

omit [β.PreservesStar] in
omit [TopologicalSpace G] in
theorem ambientAction_mem (g : G) (x : W) : ambientAction (δ := δ) ν g x.val ∈ W :=
  closure_span_map_mem (((ambientAction (δ := δ) ν).toContinuousLinearMap g).toLinearMap)
    ((ambientAction (δ := δ) ν).toContinuousLinearMap g).continuous W isClosed_closure
    (by rintro _ ⟨⟨v,n⟩,rfl⟩; exact (ambientAction_tmul ν a g v n).symm ▸ (tmul e (E.act g v) (ν g n)).property) x.property

def act (g : G) : W ≃ₗᵢ[ℂ] W where
  toFun x := ⟨ambientAction (δ := δ) ν g x.val,ambientAction_mem ν a g x⟩
  invFun x := ⟨ambientAction (δ := δ) ν g⁻¹ x.val,ambientAction_mem ν a g⁻¹ x⟩
  left_inv x := Subtype.ext (by change ambientAction (δ := δ) ν g⁻¹ (ambientAction (δ := δ) ν g x.val) = x.val; rw [← (ambientAction (δ := δ) ν).mul_apply,inv_mul_cancel,(ambientAction (δ := δ) ν).one_apply])
  right_inv x := Subtype.ext (by change ambientAction (δ := δ) ν g (ambientAction (δ := δ) ν g⁻¹ x.val) = x.val; rw [← (ambientAction (δ := δ) ν).mul_apply,mul_inv_cancel,(ambientAction (δ := δ) ν).one_apply])
  map_add' x y := Subtype.ext (map_add (ambientAction (δ := δ) ν g) x.val y.val)
  map_smul' r x := Subtype.ext ((ambientAction (δ := δ) ν).map_smul g r x.val)
  norm_map' x := (ambientAction (δ := δ) ν).norm_apply g x.val

omit [β.PreservesStar] in
omit [TopologicalSpace G] in
@[simp] theorem act_tmul (g : G) (v : (M).V) (n : N) : act ν a g (tmul e v n) = tmul e (E.act g v) (ν g n) :=
  Subtype.ext (ambientAction_tmul ν a g v n)

omit [TopologicalSpace G] in
theorem tensorCoeff_equivariant (g : G) (c : MinimalTensor B N) :
    ambientAction (δ := δ) ν g (tensorCoeff e c) = tensorCoeff e (minimalAction β ν g c) := by
  have hh := minimalMapBoth_comp (e.coeff) (NonUnitalStarAlgHom.id ℂ N) (actionHom (δ) g) (actionHom ν g)
  have h := minimalMapBoth_comp (actionHom β g) (actionHom ν g) (e.coeff) (NonUnitalStarAlgHom.id ℂ N)
  have he : (actionHom (δ) g).comp (e.coeff) = (e.coeff).comp (actionHom β g) :=
    NonUnitalStarAlgHom.ext (a.coeff_equivariant g)
  have hn : (actionHom ν g).comp (NonUnitalStarAlgHom.id ℂ N) = (NonUnitalStarAlgHom.id ℂ N).comp (actionHom ν g) := rfl
  change (minimalMapBoth (actionHom (δ) g) (actionHom ν g)).comp (minimalMapBoth (e.coeff) (NonUnitalStarAlgHom.id ℂ N)) c =
    (minimalMapBoth (e.coeff) (NonUnitalStarAlgHom.id ℂ N)).comp (minimalMapBoth (actionHom β g) (actionHom ν g)) c
  rw [← hh,← h,he,hn]

omit [TopologicalSpace G] in
theorem act_right_spec (g : G) (x : W) (c : MinimalTensor B N) :
    act ν a g (right e c x) = right e (minimalAction β ν g c) (act ν a g x) := by
  apply Subtype.ext
  change ambientAction (δ := δ) ν g (x.val * tensorCoeff e c) =
    ambientAction (δ := δ) ν g x.val * tensorCoeff e (minimalAction β ν g c)
  rw [map_mul,tensorCoeff_equivariant ν a]

omit [TopologicalSpace G] in
theorem act_inner_spec (g : G) (x y : W) :
    pair e (act ν a g x) (act ν a g y) = minimalAction β ν g (pair e x y) := by
  apply coeff_injective e
  rw [tensorCoeff_pair,← tensorCoeff_equivariant ν a,tensorCoeff_pair]
  change star (ambientAction (δ := δ) ν g x.val) * ambientAction (δ := δ) ν g y.val =
    ambientAction (δ := δ) ν g (star x.val*y.val)
  change star (actionHom (ambientAction (δ := δ) ν) g x.val) * actionHom (ambientAction (δ := δ) ν) g y.val =
    actionHom (ambientAction (δ := δ) ν) g (star x.val*y.val)
  rw [map_mul,map_star]

abbrev equivariantModule : EquivariantHilbertModule (minimalAction β ν) where
  hilbert := H
  act := act ν a
  act_one x := Subtype.ext ((ambientAction (δ := δ) ν).one_apply x.val)
  act_mul g h x := Subtype.ext ((ambientAction (δ := δ) ν).mul_apply g h x.val)
  act_right := act_right_spec ν a
  act_inner := act_inner_spec ν a

variable [E.StronglyContinuous] [ν.StronglyContinuous]

omit [β.PreservesStar] in
theorem continuous_act (x : W) : Continuous fun g : G => act ν a g x := by
  have hi : ∀ g : G, Isometry (act ν a g).toLinearIsometry.toContinuousLinearMap := fun g => (act ν a g).isometry
  have hC : ∀ x ∈ Set.range (fun p : (M).V × N => tmul e p.1 p.2), Continuous fun g : G => act ν a g x := by
    rintro _ ⟨⟨v,n⟩,rfl⟩
    have hv := EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := E) v
    have hn := IsometricAction.StronglyContinuous.continuous_orbit (α := ν) n
    exact ((tmulCLM e).continuous₂.comp (hv.prodMk hn)).congr (fun g => (act_tmul ν a g v n).symm)
  exact @continuous_of_dense_linear_span G W _ _ _ (fun g => (act ν a g).toLinearIsometry.toContinuousLinearMap) hi _
    (dense_tmul_span e) hC x

instance equivariantModule_continuous : (equivariantModule ν a).StronglyContinuous := ⟨continuous_act ν a⟩

end Bost.KK.External.TensorModel
