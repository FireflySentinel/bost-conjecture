module

public import Mathlib

@[expose] public section

namespace OAI

open scoped Classical BigOperators ComplexInnerProductSpace
noncomputable section
namespace TorsionFreeBass.Regular

abbrev Hilbert (G : Type*) := lp (fun _ : G => ℂ) 2

def permute {X : Type*} (s : Equiv.Perm X) : Hilbert X ≃ₗᵢ[ℂ] Hilbert X where
  toFun x := ⟨fun i => x (s.symm i), memℓp_gen <|
    (s.symm.summable_iff).mpr (x.2.summable (by norm_num))⟩
  invFun x := ⟨fun i => x (s i), memℓp_gen <|
    (s.summable_iff).mpr (x.2.summable (by norm_num))⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; rfl
  map_smul' a x := by ext i; rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact s.symm.tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal)

@[simp] lemma permute_apply {X : Type*} (s : Equiv.Perm X) (x : Hilbert X) (i : X) :
    permute s x i = x (s.symm i) := rfl

variable {G : Type*} [Group G]

def leftShift (g : G) : Hilbert G ≃ₗᵢ[ℂ] Hilbert G := permute (Equiv.mulLeft g)
def rightShift (g : G) : Hilbert G ≃ₗᵢ[ℂ] Hilbert G := permute (Equiv.mulRight g)

@[simp] lemma leftShift_apply (g : G) (x : Hilbert G) (h : G) :
    leftShift g x h = x (g⁻¹ * h) := rfl

@[simp] lemma rightShift_apply (g : G) (x : Hilbert G) (h : G) :
    rightShift g x h = x (h * g⁻¹) := rfl

lemma left_right_commute (g h : G) (x : Hilbert G) :
    leftShift g (rightShift h x) = rightShift h (leftShift g x) := by
  ext k
  simp [mul_assoc]

@[simp] lemma rightShift_inv (g : G) (x : Hilbert G) :
    rightShift g (rightShift g⁻¹ x) = x := by
  ext k
  simp [mul_assoc]

def leftRegular : G →* (Hilbert G →L[ℂ] Hilbert G) where
  toFun g := (leftShift g).toContinuousLinearEquiv.toContinuousLinearMap
  map_one' := by ext x h; simp
  map_mul' g h := by ext x k; simp [mul_assoc]

@[simp] lemma leftRegular_apply (g : G) (x : Hilbert G) :
    leftRegular g x = leftShift g x := rfl

def delta (g : G) : Hilbert G := lp.single 2 g 1

omit [Group G] in
@[simp] lemma delta_apply (g h : G) : delta g h = if h = g then 1 else 0 := by
  simp [delta, lp.single_apply, Pi.single_apply]

@[simp] lemma rightShift_delta (g h : G) : rightShift g (delta h) = delta (h * g) := by
  ext k
  simp [mul_inv_eq_iff_eq_mul]

omit [Group G] in
lemma inner_delta (g : G) (x : Hilbert G) : inner ℂ (delta g) x = x g := by
  simp [delta, lp.inner_single_left]

lemma projection_rightShift (M : Submodule ℂ (Hilbert G)) [M.HasOrthogonalProjection]
    (hM : ∀ g x, x ∈ M → rightShift g x ∈ M) (g : G) (x : Hilbert G) :
    M.starProjection (rightShift g x) = rightShift g (M.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hM g _ (M.starProjection_apply_mem x)
  · intro w hw
    calc
      inner ℂ (rightShift g x - rightShift g (M.starProjection x)) w =
          inner ℂ (rightShift g (x - M.starProjection x))
            (rightShift g (rightShift g⁻¹ w)) := by rw [map_sub, rightShift_inv]
      _ = inner ℂ (x - M.starProjection x) (rightShift g⁻¹ w) :=
        (rightShift g).inner_map_map _ _
      _ = 0 := M.starProjection_inner_eq_zero x _ (hM _ _ hw)

end TorsionFreeBass.Regular
end

end OAI
