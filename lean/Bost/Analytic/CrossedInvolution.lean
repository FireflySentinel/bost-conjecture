module

public import Definitions.Analytic.CrossedInvolution

public import Bost.Analytic.CovariantRepresentation

@[expose] public section

noncomputable section

namespace Bost

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]

namespace CrossedProduct

variable (α : IsometricAction 𝕜 G A)

def invertLabels : G ≃ G := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩

def involution (a : CrossedProduct α) : CrossedProduct α :=
  mk (fun g => α g (star (a g⁻¹))) (by
    have h := (invertLabels (G := G)).summable_iff.mpr a.summable_norm
    simpa only [Function.comp_def, invertLabels, Equiv.coe_fn_mk, α.norm_apply, norm_star] using h)

@[simp] theorem involution_apply (a : CrossedProduct α) (g : G) :
    involution α a g = α g (star (a g⁻¹)) := rfl

theorem norm_involution (a : CrossedProduct α) : ‖involution α a‖ = ‖a‖ := by
  simp only [norm_eq_tsum, involution_apply, α.norm_apply, norm_star]
  exact (invertLabels (G := G)).tsum_eq fun g => ‖a g‖

def involutionAdd : CrossedProduct α →+ CrossedProduct α where
  toFun := involution α
  map_zero' := by ext g; simp
  map_add' a b := by ext g; simp [map_add]

theorem continuous_involution : Continuous (involution α) :=
  (AddMonoidHomClass.isometry_of_norm (involutionAdd α) (norm_involution α)).continuous

theorem involution_single (g : G) (a : A) :
    involution α (single g a) = single g⁻¹ (α g⁻¹ (star a)) := by
  ext h
  by_cases eh : h = g⁻¹
  · subst h; simp
  · have he : h⁻¹ ≠ g := by
      intro e
      exact eh (by rw [← e, inv_inv])
    simp [single_apply_of_ne eh, single_apply_of_ne he]

variable [α.PreservesStar]

theorem involution_involution (a : CrossedProduct α) : involution α (involution α a) = a := by
  ext g
  rw [involution_apply, involution_apply, inv_inv, ← IsometricAction.PreservesStar.map_star,
    star_star, ← α.mul_apply, mul_inv_cancel, α.one_apply]

variable [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

omit [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
private theorem involution_single_mul_single (g h : G) (a b : A) :
    involution α (single g a * single h b) =
      involution α (single h b) * involution α (single g a) := by
  simp only [single_mul_single, involution_single, mul_inv_rev, star_mul]
  have hb : α (h⁻¹ * g⁻¹) (star (α g b)) = α h⁻¹ (star b) := by
    rw [← IsometricAction.PreservesStar.map_star, ← α.mul_apply, inv_mul_cancel_right]
  rw [(α (h⁻¹ * g⁻¹)).map_mul, hb, α.mul_apply]

omit [StarRing A] [CStarRing A] [α.PreservesStar] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
private theorem add_eq_of_single (L R : CrossedProduct α →+ CrossedProduct α)
    (hL : Continuous L) (hR : Continuous R) (h : ∀ g a, L (single g a) = R (single g a))
    (x : CrossedProduct α) : L x = R x := by
  have hx := x.hasSum_single.map L hL
  have hy := x.hasSum_single.map R hR
  change HasSum (fun g => R (single g (x g))) (R x) at hy
  have he : (fun g => R (single g (x g))) = fun g => L (single g (x g)) :=
    funext fun g => (h g (x g)).symm
  rw [he] at hy
  exact hx.unique hy

private theorem involution_single_mul (g : G) (a : A) (b : CrossedProduct α) :
    involution α (single g a * b) = involution α b * involution α (single g a) := by
  let ml := ContinuousLinearMap.mul 𝕜 (CrossedProduct α) (single g a)
  let mr := (ContinuousLinearMap.mul 𝕜 (CrossedProduct α)).flip (involution α (single g a))
  let L := (involutionAdd α).comp ml.toLinearMap.toAddMonoidHom
  let R := mr.toLinearMap.toAddMonoidHom.comp (involutionAdd α)
  exact add_eq_of_single α L R ((continuous_involution α).comp ml.continuous)
    (mr.continuous.comp (continuous_involution α))
    (fun h b => involution_single_mul_single α g h a b) b

theorem involution_mul (a b : CrossedProduct α) :
    involution α (a * b) = involution α b * involution α a := by
  let ml := ContinuousLinearMap.mul 𝕜 (CrossedProduct α) (involution α b)
  let mr := (ContinuousLinearMap.mul 𝕜 (CrossedProduct α)).flip b
  let L := (involutionAdd α).comp mr.toLinearMap.toAddMonoidHom
  let R := ml.toLinearMap.toAddMonoidHom.comp (involutionAdd α)
  exact add_eq_of_single α L R ((continuous_involution α).comp mr.continuous)
    (ml.continuous.comp (continuous_involution α))
    (fun g x => involution_single_mul α g x b) a

instance : StarRing (CrossedProduct α) where
  star := involution α
  star_involutive := involution_involution α
  star_mul := involution_mul α
  star_add := (involutionAdd α).map_add

@[simp] theorem star_apply (a : CrossedProduct α) (g : G) :
    (star a) g = α g (star (a g⁻¹)) := rfl

instance : NormedStarGroup (CrossedProduct α) where
  norm_star_le a := (norm_involution α a).le

end CrossedProduct

end Bost
