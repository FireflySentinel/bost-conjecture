module

public import Bost.KK.Orbit.Permutation

@[expose] public noncomputable section

open scoped Classical

namespace Bost.KK.Orbit

open Analytic Statement Coproduct

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {B : Type u} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] {G : Type v} [Group G] {β : IsometricAction 𝕜 G B}
  (T : Type) [MulAction G T] (D : EquivariantHilbertModule.{w} β)

local notation "M" => fun _ : T => EquivariantHilbertModule.hilbert D
local notation "P" => pre M (Fact.out : IsCStar 𝕜 B)
local notation "H" => moduleSum M

theorem permute_one : permute T D 1 = ContinuousLinearMap.id 𝕜 _ := by
  apply ext M
  intro i x
  rw [permute_inj, one_smul, D.act_one]
  rfl

theorem permute_mul (g k : G) :
    permute T D (g * k) = (permute T D g).comp (permute T D k) := by
  apply ext M
  intro i x
  rw [permute_inj, ContinuousLinearMap.comp_apply, permute_inj, permute_inj, mul_smul, D.act_mul]

theorem permute_inner (g : G) (x y : (H).V) :
    (H).inner (permute T D g x) (permute T D g y) = β g ((H).inner x y) := by
  have hd := (P).denseRange_embed.prodMap (P).denseRange_embed
  have hc := (P).continuous_inner
  have hb : Continuous (β g) := (show Isometry (β g) from by
    rw [isometry_iff_dist_eq]
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, β.norm_apply]).continuous
  refine isClosed_property hd (isClosed_eq
    (hc.comp ((permute T D g).continuous.prodMap (permute T D g).continuous)) (hb.comp hc))
      ?_ (x,y)
  rintro ⟨a,b⟩
  change (H).inner (permute T D g ((P).embed a)) (permute T D g ((P).embed b)) =
    β g ((H).inner ((P).embed a) ((P).embed b))
  rw [permute, (P).extend_embed, (P).extend_embed, (P).inner_embed, (P).inner_embed]
  exact finite_inner T D g a b

def sumAction (g : G) : (H).V ≃ₗᵢ[𝕜] (H).V where
  toFun := permute T D g
  invFun := permute T D g⁻¹
  left_inv x := by
    change ((permute T D g⁻¹).comp (permute T D g)) x = _
    rw [← permute_mul, inv_mul_cancel, permute_one]
    rfl
  right_inv x := by
    change ((permute T D g).comp (permute T D g⁻¹)) x = _
    rw [← permute_mul, mul_inv_cancel, permute_one]
    rfl
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' x := by
    have h := congrArg (‖·‖) (permute_inner T D g x x)
    rw [β.norm_apply, HilbertModule.inner_norm, HilbertModule.inner_norm] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

abbrev onSum : EquivariantHilbertModule.{w} β where
  hilbert := H
  act := sumAction T D
  act_one x := by change permute T D 1 x = x; rw [permute_one]; rfl
  act_mul g k x := by change permute T D (g*k) x = _; rw [permute_mul]; rfl
  act_right g x b := by
    have h : (permute T D g).comp ((H).right b) = ((H).right (β g b)).comp (permute T D g) := by
      apply ext M
      intro i y
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        right_inj, permute_inj, permute_inj, right_inj, D.act_right]
    exact DFunLike.congr_fun h x
  act_inner := permute_inner T D

theorem act_inj (g : G) (i : T) (x : D.hilbert.V) :
    (onSum T D).act g (inj M i x) = inj M (g • i) (D.act g x) :=
  permute_inj T D g i x


variable [TopologicalSpace G] [D.StronglyContinuous] [TopologicalSpace T] [DiscreteTopology T]
  [ContinuousSMul G T]

instance stronglyContinuous : (onSum T D).StronglyContinuous where
  continuous_orbit := by
    refine Coproduct.induction M (Q := fun x => Continuous fun g => (onSum T D).act g x)
      (closed_continuous (fun g x => (onSum T D).act g x) 1 one_pos ?_) ?_ ?_ ?_
    · intro g a b
      rw [((onSum T D).act g).isometry.dist_eq, one_mul]
    · simp only [map_zero]
      exact continuous_const
    · intro a b ha hb
      simp only [map_add]
      exact ha.add hb
    · intro i x
      rw [show (fun t => (onSum T D).act t (inj M i x)) =
        (fun t => inj M (t • i) (D.act t x)) from funext fun t => act_inj T D t i x]
      rw [continuous_iff_continuousAt]
      intro g
      have hd := EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := D) x
      have hc : Continuous fun t : G => t • i := continuous_id.smul continuous_const
      refine ((inj M (g • i)).continuous.comp hd).continuousAt.congr ?_
      filter_upwards [hc.continuousAt (isOpen_discrete {g • i} |>.mem_nhds (Set.mem_singleton _))] with k hk
      change k • i = g • i at hk
      change inj M (g • i) (D.act k x) = inj M (k • i) (D.act k x)
      rw [hk]

end Bost.KK.Orbit
