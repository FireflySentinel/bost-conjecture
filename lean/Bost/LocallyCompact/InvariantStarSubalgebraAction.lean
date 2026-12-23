module

public import Bost.LocallyCompact.HaarConvolution
public import Bost.Analytic.CrossedInvolution
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

noncomputable section

namespace Bost.IsometricAction

variable {G A : Type*} [Group G] [CStarAlgebra A] (α : IsometricAction ℂ G A)
    (S : StarSubalgebra ℂ A) (hS : ∀ g a, a ∈ S → α g a ∈ S)

def subalgebraActionEquiv (g : G) : RingAut S where
  toFun x := ⟨α g x.val,hS g _ x.property⟩
  invFun x := ⟨α g⁻¹ x.val,hS g⁻¹ _ x.property⟩
  left_inv x := Subtype.ext (by change α g⁻¹ (α g x.val)=x.val; rw [← α.mul_apply,inv_mul_cancel,α.one_apply])
  right_inv x := Subtype.ext (by change α g (α g⁻¹ x.val)=x.val; rw [← α.mul_apply,mul_inv_cancel,α.one_apply])
  map_add' x y := Subtype.ext (map_add (α g) x.val y.val)
  map_mul' x y := Subtype.ext (map_mul (α g) x.val y.val)

local instance : Group (RingAut S) := RingAut.instGroup _

def onStarSubalgebra : IsometricAction ℂ G S where
  toMonoidHom :=
    { toFun := subalgebraActionEquiv α S hS
      map_one' := RingEquiv.ext fun x => Subtype.ext (α.one_apply x.val)
      map_mul' g h := RingEquiv.ext fun x => Subtype.ext (α.mul_apply g h x.val) }
  norm_toMonoidHom g x := α.norm_apply g x.val
  smul_toMonoidHom g z x := Subtype.ext (α.map_smul g z x.val)

@[simp] theorem onStarSubalgebra_apply_val (g : G) (x : S) :
    ((α.onStarSubalgebra S hS) g x).val=α g x.val := rfl

instance [α.PreservesStar] : (α.onStarSubalgebra S hS).PreservesStar :=
  ⟨fun g x => Subtype.ext (PreservesStar.map_star g x.val)⟩

instance [TopologicalSpace G] [α.StronglyContinuous] : (α.onStarSubalgebra S hS).StronglyContinuous :=
  ⟨fun x => (StronglyContinuous.continuous_orbit (α := α) x.val).subtype_mk (fun g => hS g _ x.property)⟩

def starSubalgebraInclusion : S →⋆ₐ[ℂ] A where
  toFun x := x.val
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

end Bost.IsometricAction
