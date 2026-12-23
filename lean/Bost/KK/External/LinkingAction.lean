module

public import Bost.KK.External.LinkingModule
public import Bost.KK.External.TensorAction
public import Bost.LocallyCompact.NormContinuousEndomorphisms
public import Bost.LocallyCompact.KasparovUnitization

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness ContinuousLinearMap TopologicalSpace

namespace Bost.KK.External.Linking

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  {B N : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  {β : IsometricAction ℂ G B} [β.PreservesStar]
  (E : EquivariantHilbertModule.{u} β) (ν : IsometricAction ℂ G N) [ν.PreservesStar]

local notation "M" => E.hilbert
local notation "U" => Unitization ℂ B
local notation "L" => Alg (M)

local instance : PartialOrder U := CStarAlgebra.spectralOrder U
local instance : StarOrderedRing U := CStarAlgebra.spectralOrderedRing U


def carrierActionSpace : EquivariantHilbertModule β.cstarUnitization :=
  HilbertModule.directSumEquivariant E.cstarUnitizedModule (HilbertModule.standardEquivariant (β := β.cstarUnitization))

local notation "D" => carrierActionSpace E

omit [TopologicalSpace G] in
theorem translate_mul_group (g h : G) (T : L) : (D).translate (g*h) T = (D).translate g ((D).translate h T) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change (D).act (g*h) (T.val ((D).act (g*h)⁻¹ x)) =
    (D).act g ((D).act h (T.val ((D).act h⁻¹ ((D).act g⁻¹ x))))
  rw [mul_inv_rev]
  have h₀ := (D).act_mul h⁻¹ g⁻¹ x
  have h₁ := (D).act_mul g h (T.val ((D).act h⁻¹ ((D).act g⁻¹ x)))
  exact (congrArg (fun y => (D).act (g*h) (T.val y)) h₀).trans h₁

omit [TopologicalSpace G] in
theorem translate_one_group (T : L) : (D).translate 1 T = T := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change (D).act 1 (T.val ((D).act (1 : G)⁻¹ x)) = T.val x
  rw [inv_one]
  exact (congrArg (fun y => (D).act 1 (T.val y)) ((D).act_one x)).trans ((D).act_one (T.val x))

def actionEquiv (g : G) : RingAut L where
  toFun := (D).translate g
  invFun := (D).translate g⁻¹
  left_inv T := by rw [← translate_mul_group,inv_mul_cancel,translate_one_group]
  right_inv T := by rw [← translate_mul_group,mul_inv_cancel,translate_one_group]
  map_add' := (D).adjointableTranslate_add g
  map_mul' := (D).adjointableTranslate_mul g

def algebraAction : IsometricAction ℂ G L where
  toMonoidHom :=
    { toFun := actionEquiv E
      map_one' := RingEquiv.ext (translate_one_group E)
      map_mul' g h := RingEquiv.ext (translate_mul_group E g h) }
  norm_toMonoidHom g T := (D).norm_translateMap_apply g (T.val)
  smul_toMonoidHom g r T := Subtype.ext (map_smul ((D).translateMap g) r T.val)

instance : (algebraAction E).PreservesStar := ⟨fun g T => (D).adjointableTranslate_star g T⟩

omit [TopologicalSpace G] in
theorem embedE_equivariant (g : G) (x : (M).V) : algebraAction E g (embedE M x) = embedE M (E.act g x) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  let Q := HilbertModule.nonUnitalStandard (B := U)
  apply ((M).unitizedHilbertModule.directSumCoordinates Q).injective
  change (E.act g ((M).unitizedHilbertModule.right (β.cstarUnitization g⁻¹ (((M).unitizedHilbertModule.directSumCoordinates Q) z).2) x),
    β.cstarUnitization g 0) =
    ((M).unitizedHilbertModule.right (((M).unitizedHilbertModule.directSumCoordinates Q) z).2 (E.act g x),0)
  let b := (((M).unitizedHilbertModule.directSumCoordinates Q) z).2
  have h := E.cstarUnitizedModule.act_right g x (β.cstarUnitization g⁻¹ b)
  have hb : β.cstarUnitization g (β.cstarUnitization g⁻¹ b) = b := by
    rw [← β.cstarUnitization.mul_apply,mul_inv_cancel,β.cstarUnitization.one_apply]
  rw [hb] at h
  exact Prod.ext h (map_zero (β.cstarUnitization.toMonoidHom g))

omit [TopologicalSpace G] in
theorem embedB_equivariant (g : G) (b : B) : algebraAction E g (embedB M b) = embedB M (β g b) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  let Q := HilbertModule.nonUnitalStandard (B := U)
  apply ((M).unitizedHilbertModule.directSumCoordinates Q).injective
  change (E.act g 0,β.cstarUnitization g ((b : U)*β.cstarUnitization g⁻¹ (((M).unitizedHilbertModule.directSumCoordinates Q) z).2)) =
    ((0 : (M).V), (β g b : U)*(((M).unitizedHilbertModule.directSumCoordinates Q) z).2)
  rw [map_zero,map_mul,← β.cstarUnitization.mul_apply,mul_inv_cancel,β.cstarUnitization.one_apply]
  exact Prod.ext rfl (congrArg (fun b : U => b * (((M).unitizedHilbertModule.directSumCoordinates Q) z).2)
    (Unitization.starMap_inr (β.starHom g) b))

omit [TopologicalSpace G] in
theorem equivariantEmbedding : TensorModel.EquivariantEmbedding (embedding (N := N) M) (algebraAction E) where
  vec_equivariant := embedE_equivariant E
  coeff_equivariant := embedB_equivariant E

end Bost.KK.External.Linking
