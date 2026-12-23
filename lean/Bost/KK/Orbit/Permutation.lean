module

public import Bost.KK.Coproduct.Continuous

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

def finite (g : G) : FiniteVectors M →ₗ[𝕜] FiniteVectors M :=
  DFinsupp.lsum 𝕜 fun i =>
    (DFinsupp.lsingle (R := 𝕜) («M» := fun _ : T => D.hilbert.V) (g • i)).comp
      (D.act g).toLinearEquiv.toLinearMap

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem finite_single (g : G) (i : T) (x : D.hilbert.V) :
    finite T D g (DFinsupp.single i x) = DFinsupp.single (g • i) (D.act g x) := by
  rw [finite, DFinsupp.lsum_single]
  rfl

theorem finite_inner_single (g : G) (i j : T) (x y : D.hilbert.V) :
    pair M (finite T D g (DFinsupp.single i x)) (finite T D g (DFinsupp.single j y)) =
      β g (pair M (DFinsupp.single i x) (DFinsupp.single j y)) := by
  rw [finite_single, finite_single]
  change (P).pair (DFinsupp.single (g • i) (D.act g x)) (DFinsupp.single (g • j) (D.act g y)) =
    β g ((P).pair (DFinsupp.single i x) (DFinsupp.single j y))
  rw [← (P).inner_embed, ← (P).inner_embed]
  change (H).inner (inj M (g • i) (D.act g x)) (inj M (g • j) (D.act g y)) =
    β g ((H).inner (inj M i x) (inj M j y))
  by_cases h : i = j
  · subst j
    rw [inj_inner, inj_inner]
    exact D.act_inner g x y
  · rw [inj_inner_ne M (mt (MulAction.injective g).eq_iff.mp h),
      inj_inner_ne M h, map_zero]

theorem finite_inner (g : G) (x y : FiniteVectors M) :
    pair M (finite T D g x) (finite T D g y) = β g (pair M x y) := by
  change (P).pair (finite T D g x) (finite T D g y) = β g ((P).pair x y)
  induction x using DFinsupp.induction with
  | h0 => rw [map_zero, (P).pair_zero_left, (P).pair_zero_left, map_zero]
  | ha i t x _ _ hx =>
    rw [map_add, (P).pair_add_left, (P).pair_add_left, map_add, hx]
    congr 1
    clear hx
    induction y using DFinsupp.induction with
    | h0 => simp
    | ha j s y _ _ hy =>
      rw [map_add, map_add, map_add, map_add, hy]
      exact congrArg (· + _) (finite_inner_single T D g i j t s)

def permute (g : G) : (H).V →L[𝕜] (H).V :=
  (P).extend P (finite T D g) 1 zero_le_one fun x => by
    rw [finite_inner, β.norm_apply, one_pow, one_mul]

theorem permute_inj (g : G) (i : T) (x : D.hilbert.V) :
    permute T D g (inj M i x) = inj M (g • i) (D.act g x) := by
  rw [permute, inj_apply, inj_apply, (P).extend_embed, finite_single]

end Bost.KK.Orbit
