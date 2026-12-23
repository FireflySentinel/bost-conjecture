module

public import Bost.KK.Coproduct.Diagonal
public import Bost.Analytic.KasparovCycle

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic RealCStar Statement

universe u v w w'


variable {𝕜 : Type} [RCLike 𝕜] {B : Type u} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] {ι : Type}

  [Fact (IsCStar 𝕜 B)] {G : Type v} [Group G] {β : IsometricAction 𝕜 G B}
  (D : ι → EquivariantHilbertModule.{w} β)

local notation "M" => fun i => EquivariantHilbertModule.hilbert (D i)
local notation "P" => pre M (Fact.out : IsCStar 𝕜 B)
local notation "H" => moduleSum M

def actionComponents (g : G) (i : ι) : (D i).hilbert.V →L[𝕜] (D i).hilbert.V :=
  ((D i).act g).toContinuousLinearEquiv.toContinuousLinearMap

omit [Fact (IsCStar 𝕜 B)] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem action_inner (g : G) (x y : FiniteVectors M) :
    pair M (diagonalLinear M (actionComponents D g) x) (diagonalLinear M (actionComponents D g) y)
      = β g (pair M x y) := by
  let s := y.support ∪ (diagonalLinear M (actionComponents D g) y).support
  rw [pair_sum M x y s Finset.subset_union_left,
    pair_sum M _ _ s Finset.subset_union_right, map_sum]
  exact Finset.sum_congr rfl fun i _ => (D i).act_inner g (x i) (y i)

def actionMap (g : G) : (H).V →L[𝕜] (H).V :=
  extend M (actionComponents D g) 1 zero_le_one fun x => by
    rw [action_inner, β.norm_apply, one_pow, one_mul]

theorem actionMap_inj (g : G) (i : ι) (x : (D i).hilbert.V) :
    actionMap D g (inj M i x) = inj M i ((D i).act g x) :=
  extend_inj M (actionComponents D g) 1 zero_le_one _ i x

theorem actionMap_one : actionMap D 1 = ContinuousLinearMap.id 𝕜 _ := by
  apply ext M
  intro i x
  rw [actionMap_inj, (D i).act_one]
  rfl

theorem actionMap_mul (g k : G) :
    actionMap D (g * k) = (actionMap D g).comp (actionMap D k) := by
  apply ext M
  intro i x
  rw [actionMap_inj, ContinuousLinearMap.comp_apply, actionMap_inj, actionMap_inj, (D i).act_mul]

theorem actionMap_inner (g : G) (x y : (H).V) :
    (H).inner (actionMap D g x) (actionMap D g y) = β g ((H).inner x y) := by
  have hd := (P).denseRange_embed.prodMap (P).denseRange_embed
  have hc := (P).continuous_inner
  have hb : Continuous (β g) := (show Isometry (β g) from by
    rw [isometry_iff_dist_eq]
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, β.norm_apply]).continuous
  refine isClosed_property hd (isClosed_eq
    (hc.comp ((actionMap D g).continuous.prodMap (actionMap D g).continuous)) (hb.comp hc))
      ?_ (x,y)
  rintro ⟨a,b⟩
  change (H).inner (actionMap D g ((P).embed a)) (actionMap D g ((P).embed b)) =
    β g ((H).inner ((P).embed a) ((P).embed b))
  rw [actionMap, extend, (P).extend_embed, (P).extend_embed, (P).inner_embed, (P).inner_embed]
  exact action_inner D g a b

def action (g : G) : (H).V ≃ₗᵢ[𝕜] (H).V where
  toFun := actionMap D g
  invFun := actionMap D g⁻¹
  left_inv x := by
    change ((actionMap D g⁻¹).comp (actionMap D g)) x = _
    rw [← actionMap_mul, inv_mul_cancel, actionMap_one]
    rfl
  right_inv x := by
    change ((actionMap D g).comp (actionMap D g⁻¹)) x = _
    rw [← actionMap_mul, mul_inv_cancel, actionMap_one]
    rfl
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' x := by
    have h := congrArg (‖·‖) (actionMap_inner D g x x)
    rw [β.norm_apply, HilbertModule.inner_norm, HilbertModule.inner_norm] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

abbrev equivariant : EquivariantHilbertModule.{w} β where
  hilbert := H
  act := action D
  act_one x := by change actionMap D 1 x = x; rw [actionMap_one]; rfl
  act_mul g k x := by change actionMap D (g*k) x = _; rw [actionMap_mul]; rfl
  act_right g x b := by
    have h : (actionMap D g).comp ((H).right b) = ((H).right (β g b)).comp (actionMap D g) := by
      apply ext M
      intro i y
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        right_inj, actionMap_inj, actionMap_inj, right_inj, (D i).act_right]
    exact DFunLike.congr_fun h x
  act_inner := actionMap_inner D

theorem act_inj (g : G) (i : ι) (x : (D i).hilbert.V) :
    (equivariant D).act g (inj M i x) = inj M i ((D i).act g x) :=
  actionMap_inj D g i x

end Bost.KK.Coproduct
