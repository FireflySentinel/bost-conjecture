module

public import Bost.Analytic.KasparovCycle
public import Bost.Analytic.HilbertModuleComplete
public import Bost.KK.Uniqueness.SelfAdjoint
public import Definitions.Analytic.CrossedInvolution
public import Definitions.LocallyCompact.StronglyContinuous

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Asymptotic

open Analytic

variable {G : Type*} [Group G] {B : Type*} [NonUnitalCStarAlgebra B]
  {β : IsometricAction ℂ G B} (E : EquivariantHilbertModule β)

def moduleTranslate (g : G) : E.hilbert.adjointable ≃+* E.hilbert.adjointable where
  toFun := E.translate g
  invFun := E.translate g⁻¹
  left_inv T := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp only [EquivariantHilbertModule.translate_val, EquivariantHilbertModule.translateMap_apply,
      inv_inv, ← E.act_mul, inv_mul_cancel, E.act_one]
  right_inv T := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp only [EquivariantHilbertModule.translate_val, EquivariantHilbertModule.translateMap_apply,
      inv_inv, ← E.act_mul, mul_inv_cancel, E.act_one]
  map_add' T S := Subtype.ext (map_add (E.translateMap g) T.val S.val)
  map_mul' T S := Subtype.ext (E.translateMap_mul g T.val S.val)

def multiplierAction : IsometricAction ℂ G E.hilbert.adjointable where
  toMonoidHom :=
    { toFun := moduleTranslate E
      map_one' := RingEquiv.ext fun T => Subtype.ext (ContinuousLinearMap.ext fun x => by
        change E.act 1 (T.val (E.act (1 : G)⁻¹ x)) = T.val x
        rw [inv_one, E.act_one, E.act_one])
      map_mul' g h := RingEquiv.ext fun T => Subtype.ext (ContinuousLinearMap.ext fun x => by
        change E.act (g * h) (T.val (E.act (g * h)⁻¹ x)) =
          E.act g (E.act h (T.val (E.act h⁻¹ (E.act g⁻¹ x))))
        rw [mul_inv_rev, E.act_mul, E.act_mul]) }
  norm_toMonoidHom g T := E.norm_translateMap_apply g T.val
  smul_toMonoidHom g r T := Subtype.ext (map_smul (E.translateMap g) r T.val)

theorem multiplierAction_apply (g : G) (T : E.hilbert.adjointable) :
    multiplierAction E g T = E.translate g T := rfl

instance : (multiplierAction E).PreservesStar where
  map_star g T := Subtype.ext ((E.translate_isAdjoint g (E.hilbert.isAdjoint_star T)).unique
    (E.hilbert.isAdjoint_star (E.translate g T)))

end Bost.Asymptotic
