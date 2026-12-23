module

public import Bost.LocallyCompact.HaarConvolution
public import Bost.Analytic.CrossedInvolution
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public section

noncomputable section
open scoped CStarAlgebra

namespace Bost.IsometricAction

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

def starHom (g : G) : A →⋆ₙₐ[ℂ] A where
  toFun := α g
  map_zero' := map_zero (α g)
  map_add' := map_add (α g)
  map_mul' := map_mul (α g)
  map_smul' := α.map_smul g
  map_star' := PreservesStar.map_star (α := α) g

theorem starMap_starHom_coordinates (g : G) (x : Unitization ℂ A) :
    Unitization.starMap (α.starHom g) x = ⟨x.fst,α g x.snd⟩ := by
  rw [Unitization.starMap_apply]
  apply Unitization.ext
  · change x.fst + 0 = x.fst
    rw [add_zero]
  · change 0 + α g x.snd = α g x.snd
    rw [zero_add]

def cstarUnitization : IsometricAction ℂ G (Unitization ℂ A) where
  toMonoidHom :=
    { toFun := fun g =>
        { toFun := Unitization.starMap (α.starHom g)
          invFun := Unitization.starMap (α.starHom g⁻¹)
          left_inv := fun x => by
            rw [α.starMap_starHom_coordinates,α.starMap_starHom_coordinates]
            apply Unitization.ext
            · rfl
            · change α g⁻¹ (α g x.snd) = x.snd
              rw [← α.mul_apply,inv_mul_cancel,α.one_apply]
          right_inv := fun x => by
            rw [α.starMap_starHom_coordinates,α.starMap_starHom_coordinates]
            apply Unitization.ext
            · rfl
            · change α g (α g⁻¹ x.snd) = x.snd
              rw [← α.mul_apply,mul_inv_cancel,α.one_apply]
          map_add' := map_add _
          map_mul' := map_mul _ }
      map_one' := RingEquiv.ext fun x => by
        change Unitization.starMap (α.starHom 1) x = x
        rw [α.starMap_starHom_coordinates,α.one_apply]
      map_mul' := fun g h => RingEquiv.ext fun x => by
        change Unitization.starMap (α.starHom (g*h)) x =
          Unitization.starMap (α.starHom g) (Unitization.starMap (α.starHom h) x)
        rw [α.starMap_starHom_coordinates,α.starMap_starHom_coordinates,α.starMap_starHom_coordinates]
        exact Unitization.ext rfl (α.mul_apply g h x.snd) }
  norm_toMonoidHom g x :=
    NonUnitalStarAlgHom.norm_map (Unitization.starMap (α.starHom g))
      (Unitization.starMap_injective (φ := α.starHom g) (α g).injective) x
  smul_toMonoidHom g b x := _root_.map_smul (Unitization.starMap (α.starHom g)) b x

theorem cstarUnitization_apply (g : G) (x : Unitization ℂ A) :
    α.cstarUnitization g x = ⟨x.fst,α g x.snd⟩ :=
  α.starMap_starHom_coordinates g x

instance : α.cstarUnitization.PreservesStar where
  map_star g := map_star (Unitization.starMap (α.starHom g))

instance [TopologicalSpace G] [α.StronglyContinuous] : α.cstarUnitization.StronglyContinuous where
  continuous_orbit x := by
    have hf (g : G) : α.cstarUnitization g x = algebraMap ℂ (Unitization ℂ A) x.fst +
        (α g x.snd : Unitization ℂ A) := Unitization.starMap_apply _ _
    simp only [hf]
    exact continuous_const.add (Unitization.continuous_inr.comp
      (StronglyContinuous.continuous_orbit (α := α) x.snd))

end Bost.IsometricAction
