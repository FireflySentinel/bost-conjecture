module

public import Definitions.Analytic.CrossedInvolution
public import Definitions.LocallyCompact.StronglyContinuous
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

noncomputable section

namespace Bost.Asymptotic

variable {G C : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra C]
  (γ : IsometricAction ℂ G C) [γ.StronglyContinuous] [γ.PreservesStar]

def unitizationTranslate (g : G) : Unitization ℂ C →⋆ₐ[ℂ] Unitization ℂ C :=
  Unitization.starMap
    { toFun := γ g
      map_smul' := γ.smul_toMonoidHom g
      map_zero' := map_zero (γ g)
      map_add' := map_add (γ g)
      map_mul' := map_mul (γ g)
      map_star' := IsometricAction.PreservesStar.map_star (α := γ) g }

omit [TopologicalSpace G] [γ.StronglyContinuous] in
theorem unitizationTranslate_apply (g : G) (x : Unitization ℂ C) :
    unitizationTranslate γ g x = Unitization.inl x.fst + (γ g x.snd : Unitization ℂ C) := by
  conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq x]
  rw [map_add]
  congr 1
  · exact AlgHomClass.commutes (unitizationTranslate γ g) x.fst
  · exact Unitization.starMap_inr _ _

omit [TopologicalSpace G] [γ.StronglyContinuous] in
theorem unitizationTranslate_mul (g h : G) (x : Unitization ℂ C) :
    unitizationTranslate γ (g * h) x = unitizationTranslate γ g (unitizationTranslate γ h x) := by
  rw [unitizationTranslate_apply, unitizationTranslate_apply γ g, unitizationTranslate_apply γ h]
  simp only [Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
    Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add]
  exact congrArg (fun c : C => Unitization.inl x.fst + (c : Unitization ℂ C))
    (DFunLike.congr_fun (map_mul γ.toMonoidHom g h) x.snd)

omit [TopologicalSpace G] [γ.StronglyContinuous] in
theorem unitizationTranslate_one (x : Unitization ℂ C) : unitizationTranslate γ 1 x = x := by
  rw [unitizationTranslate_apply]
  have h : γ 1 x.snd = x.snd := DFunLike.congr_fun (map_one γ.toMonoidHom) x.snd
  rw [h, Unitization.inl_fst_add_inr_snd_eq]

def unitizationAction : IsometricAction ℂ G (Unitization ℂ C) where
  toMonoidHom :=
    { toFun := fun g =>
        { toFun := unitizationTranslate γ g
          invFun := unitizationTranslate γ g⁻¹
          left_inv := fun x => by
            rw [← unitizationTranslate_mul, inv_mul_cancel, unitizationTranslate_one]
          right_inv := fun x => by
            rw [← unitizationTranslate_mul, mul_inv_cancel, unitizationTranslate_one]
          map_mul' := map_mul (unitizationTranslate γ g)
          map_add' := map_add (unitizationTranslate γ g) }
      map_one' := RingEquiv.ext (unitizationTranslate_one γ)
      map_mul' := fun g h => RingEquiv.ext (unitizationTranslate_mul γ g h) }
  norm_toMonoidHom g x := by
    change ‖unitizationTranslate γ g x‖ = ‖x‖
    refine le_antisymm (NonUnitalStarAlgHom.norm_apply_le (unitizationTranslate γ g) x) ?_
    have h := NonUnitalStarAlgHom.norm_apply_le (unitizationTranslate γ g⁻¹)
      (unitizationTranslate γ g x)
    rwa [← unitizationTranslate_mul, inv_mul_cancel, unitizationTranslate_one] at h
  smul_toMonoidHom g c x := map_smul (unitizationTranslate γ g) c x

omit [TopologicalSpace G] [γ.StronglyContinuous] in
theorem unitizationAction_apply (g : G) (x : Unitization ℂ C) :
    unitizationAction γ g x = unitizationTranslate γ g x := rfl

omit [TopologicalSpace G] [γ.StronglyContinuous] in
theorem unitizationAction_inr (g : G) (c : C) :
    unitizationAction γ g (c : Unitization ℂ C) = (γ g c : Unitization ℂ C) := by
  rw [unitizationAction_apply, unitizationTranslate_apply]
  simp only [Unitization.fst_inr, Unitization.inl_zero, zero_add, Unitization.snd_inr]

instance : (unitizationAction γ).PreservesStar where
  map_star g x := map_star (unitizationTranslate γ g) x

instance : (unitizationAction γ).StronglyContinuous where
  continuous_orbit x := by
    have h : Continuous fun g : G => Unitization.inl x.fst + (γ g x.snd : Unitization ℂ C) :=
      continuous_const.add ((Unitization.isometry_inr (𝕜 := ℂ) (A := C)).continuous.comp
        (IsometricAction.StronglyContinuous.continuous_orbit (α := γ) x.snd))
    exact h.congr fun g => (unitizationTranslate_apply γ g x).symm

end Bost.Asymptotic
