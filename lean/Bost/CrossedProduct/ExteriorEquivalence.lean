module

public import Bost.CrossedProduct.Basic

@[expose] public section

noncomputable section

namespace Bost.CrossedProduct

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G]
variable [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [CompleteSpace A]
variable {α β : IsometricAction 𝕜 G A}

structure ExteriorChange (α β : IsometricAction 𝕜 G A) where
  coefficient : G → A ≃ₗᵢ[𝕜] A
  twisted_mul (g h : G) (a b : A) :
    coefficient (g * h) (a * β g b) = coefficient g a * α g (coefficient h b)

namespace ExteriorChange

variable (U : ExteriorChange α β)

def linearIsometryEquiv : CrossedProduct β ≃ₗᵢ[𝕜] CrossedProduct α where
  toFun a := CrossedProduct.mk (α := α) (fun g => U.coefficient g (a g))
    (by simpa only [LinearIsometryEquiv.norm_map] using a.summable_norm)
  invFun a := CrossedProduct.mk (α := β) (fun g => (U.coefficient g).symm (a g))
    (by simpa only [LinearIsometryEquiv.norm_map] using a.summable_norm)
  left_inv a := CrossedProduct.ext fun g => (U.coefficient g).symm_apply_apply (a g)
  right_inv a := CrossedProduct.ext fun g => (U.coefficient g).apply_symm_apply (a g)
  map_add' a b := CrossedProduct.ext fun g => map_add (U.coefficient g) (a g) (b g)
  map_smul' c a := CrossedProduct.ext fun g => map_smul (U.coefficient g) c (a g)
  norm_map' a := by
    rw [norm_eq_tsum, norm_eq_tsum]
    exact tsum_congr fun g => (U.coefficient g).norm_map (a g)

@[simp] theorem linearIsometryEquiv_apply (a : CrossedProduct β) (g : G) :
    U.linearIsometryEquiv a g = U.coefficient g (a g) := rfl

theorem map_mul (a b : CrossedProduct β) :
    U.linearIsometryEquiv (a * b) = U.linearIsometryEquiv a * U.linearIsometryEquiv b := by
  ext k
  rw [linearIsometryEquiv_apply, mul_apply, mul_apply,
    (summable_mul_conv a b k).map_tsum (U.coefficient k) (U.coefficient k).continuous]
  apply tsum_congr
  intro g
  simpa only [mul_inv_cancel_left, linearIsometryEquiv_apply] using U.twisted_mul g (g⁻¹ * k) (a g) (b (g⁻¹ * k))

def ringEquiv : CrossedProduct β ≃+* CrossedProduct α where
  toEquiv := U.linearIsometryEquiv.toEquiv
  map_add' := U.linearIsometryEquiv.map_add
  map_mul' := U.map_mul

end ExteriorChange

section Units

variable {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]
variable {α β : IsometricAction 𝕜 G R}

omit [CompleteSpace R] in
theorem norm_mul_unit (u : Rˣ) (hu : ‖(u : R)‖ ≤ 1) (hv : ‖(↑u⁻¹ : R)‖ ≤ 1) (a : R) :
    ‖a * (u : R)‖ = ‖a‖ := by
  apply le_antisymm
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  · calc
      ‖a‖ = ‖a * (u : R) * (↑u⁻¹ : R)‖ := by simp [mul_assoc]
      _ ≤ ‖a * (u : R)‖ * ‖(↑u⁻¹ : R)‖ := norm_mul_le _ _
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hv

def unitRight (u : Rˣ) (hu : ‖(u : R)‖ ≤ 1) (hv : ‖(↑u⁻¹ : R)‖ ≤ 1) : R ≃ₗᵢ[𝕜] R where
  toFun a := a * (u : R)
  invFun a := a * (↑u⁻¹ : R)
  left_inv a := by simp [mul_assoc]
  right_inv a := by simp [mul_assoc]
  map_add' a b := add_mul a b u
  map_smul' c a := smul_mul_assoc c a u
  norm_map' := norm_mul_unit u hu hv

def ExteriorChange.ofUnits (u : G → Rˣ) (hu : ∀ g, ‖(u g : R)‖ ≤ 1)
    (hv : ∀ g, ‖(↑(u g)⁻¹ : R)‖ ≤ 1)
    (hc : ∀ g h, (u (g * h) : R) = (u g : R) * α g (u h : R))
    (ht : ∀ g a, β g a = (u g : R) * α g a * (↑(u g)⁻¹ : R)) : ExteriorChange α β where
  coefficient g := unitRight (u g) (hu g) (hv g)
  twisted_mul g h a b := by
    change a * β g b * (u (g * h) : R) = (a * (u g : R)) * α g (b * (u h : R))
    simp [hc, ht, mul_assoc]

@[simp] theorem ExteriorChange.ofUnits_apply (u : G → Rˣ) (hu) (hv) (hc) (ht)
    (a : CrossedProduct β) (g : G) :
    (ExteriorChange.ofUnits (α := α) u hu hv hc ht).ringEquiv a g = a g * (u g : R) := rfl

section Embedded

variable {γ δ : IsometricAction 𝕜 G A}
variable (e : A →ₙₐ[𝕜] R) (he : Isometry e)
variable (closed_right : ∀ a : A, ∀ b : R, e a * b ∈ Set.range e)

def rightLift (b : R) (a : A) : A := (closed_right a b).choose

omit [CompleteSpace A] [CompleteSpace R] in
theorem rightLift_apply (b : R) (a : A) : e (rightLift e closed_right b a) = e a * b :=
  (closed_right a b).choose_spec

def unitRightOnIdeal (u : Rˣ) (hu : ‖(u : R)‖ ≤ 1) (hv : ‖(↑u⁻¹ : R)‖ ≤ 1) : A ≃ₗᵢ[𝕜] A where
  toFun := rightLift e closed_right u
  invFun := rightLift e closed_right (↑u⁻¹ : R)
  left_inv a := he.injective (by simp [rightLift_apply, mul_assoc])
  right_inv a := he.injective (by simp [rightLift_apply, mul_assoc])
  map_add' a b := he.injective (by simp [rightLift_apply, add_mul])
  map_smul' c a := he.injective (by simp [rightLift_apply])
  norm_map' a := by
    have hn (x : A) : ‖e x‖ = ‖x‖ := by
      simpa [dist_eq_norm] using he.dist_eq x 0
    change ‖rightLift e closed_right (u : R) a‖ = ‖a‖
    rw [← hn, rightLift_apply, norm_mul_unit u hu hv, hn]

def ExteriorChange.ofIdealUnits (u : G → Rˣ) (hu : ∀ g, ‖(u g : R)‖ ≤ 1)
    (hv : ∀ g, ‖(↑(u g)⁻¹ : R)‖ ≤ 1)
    (hc : ∀ g h, (u (g * h) : R) = (u g : R) * α g (u h : R))
    (hγ : ∀ g a, e (γ g a) = α g (e a))
    (hδ : ∀ g a, e (δ g a) = (u g : R) * α g (e a) * (↑(u g)⁻¹ : R)) : ExteriorChange γ δ where
  coefficient g := unitRightOnIdeal e he closed_right (u g) (hu g) (hv g)
  twisted_mul g h a b := by
    apply he.injective
    change e (rightLift e closed_right (u (g * h) : R) (a * δ g b)) =
      e (rightLift e closed_right (u g : R) a * γ g (rightLift e closed_right (u h : R) b))
    simp [rightLift_apply, hc, hγ, hδ, mul_assoc]

end Embedded

end Units

end Bost.CrossedProduct
