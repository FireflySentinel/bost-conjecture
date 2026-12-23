module

public import Bost.Analytic.KasparovCycle
public import Bost.Analytic.CrossedInvolution
public import Bost.Analytic.CovariantRepresentation

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [NormedRing B] [StarRing B] [CStarRing B]
  [NormedAlgebra 𝕜 B] [CompleteSpace B] [StarModule 𝕜 B]

abbrev standardHilbertModule : HilbertModule 𝕜 B where
  V := B
  normedGroup := inferInstance
  normedSpace := inferInstance
  complete := inferInstance
  right := (ContinuousLinearMap.mul 𝕜 B).flip
  right_mul b c x := (mul_assoc x b c).symm
  right_bound b x := by
    change ‖x * b‖ ≤ ‖b‖ * ‖x‖
    rw [mul_comm]
    exact norm_mul_le _ _
  inner x y := star x * y
  inner_add x y z := mul_add _ _ _
  inner_smul r x y := mul_smul_comm _ _ _
  inner_right x y b := (mul_assoc _ _ _).symm
  inner_star x y := by rw [star_mul, star_star]
  inner_positive x := ⟨x, rfl⟩
  inner_norm x := by rw [CStarRing.norm_star_mul_self, pow_two]
  inner_bound x y := (norm_mul_le _ _).trans_eq (congrArg (· * ‖y‖) (norm_star x))

variable (β : IsometricAction 𝕜 G B) [β.PreservesStar]

abbrev standardEquivariantModule : EquivariantHilbertModule β where
  hilbert := standardHilbertModule
  act g :=
    { toLinearEquiv :=
        { (β g).toAddEquiv with map_smul' := β.map_smul g }
      norm_map' := β.norm_apply g }
  act_one := β.one_apply
  act_mul := β.mul_apply
  act_right g x b := map_mul (β g) x b
  act_inner g x y := by
    change star (β g x) * β g y = β g (star x * y)
    rw [map_mul, IsometricAction.PreservesStar.map_star]

def standardLeft : B →ₙₐ[𝕜] (B →L[𝕜] B) where
  toFun := ContinuousLinearMap.mul 𝕜 B
  map_zero' := map_zero (ContinuousLinearMap.mul 𝕜 B)
  map_add' := map_add (ContinuousLinearMap.mul 𝕜 B)
  map_smul' := map_smul (ContinuousLinearMap.mul 𝕜 B)
  map_mul' x y := ContinuousLinearMap.ext fun z => mul_assoc x y z

omit [StarModule 𝕜 B] in
theorem standardLeft_isAdjoint (b : B) :
    (standardHilbertModule (𝕜 := 𝕜) (B := B)).IsAdjoint (standardLeft b) (standardLeft (star b)) := by
  intro x y
  change star (b * x) * y = star x * (star b * y)
  rw [star_mul, mul_assoc]

omit [StarModule 𝕜 B] in
theorem standardLeft_rankOne (b : B) :
    standardLeft (𝕜 := 𝕜) b = (standardHilbertModule (𝕜 := 𝕜)).rankOne b 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change b * x = b * (star (1 : B) * x)
  rw [star_one, one_mul]

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    {α : IsometricAction 𝕜 G A} (φ : A →⋆ₙₐ[𝕜] B)
    (hn : ∀ a, ‖φ a‖ ≤ ‖a‖) (he : ∀ g a, φ (α g a) = β g (φ a))

def homomorphismCycle : KasparovCycle α β where
  E := standardEquivariantModule β
  countablyGenerated := by
    refine ⟨fun _ => 1, fun x => subset_closure ?_⟩
    apply Submodule.subset_span
    exact ⟨0, x, one_mul x⟩
  grading := 1
  grading_star := by simp
  grading_square := mul_one _
  grading_equivariant g := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    exact (standardEquivariantModule β).act_inv g x
  representation := standardLeft.comp φ.toNonUnitalAlgHom
  representation_star a := by
    change (standardHilbertModule (𝕜 := 𝕜)).IsAdjoint (standardLeft (φ a)) (standardLeft (φ (star a)))
    rw [map_star]
    exact standardLeft_isAdjoint (φ a)
  representation_bound a := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (φ a)) ?_).trans (hn a)
    intro x
    exact norm_mul_le (φ a) x
  representation_even a := by change 1 * standardLeft (φ a) = standardLeft (φ a) * 1; rw [one_mul, mul_one]
  representation_equivariant g a := by
    apply ContinuousLinearMap.ext
    intro x
    change β g (φ a * β g⁻¹ x) = φ (α g a) * x
    rw [map_mul, he, ← β.mul_apply, mul_inv_cancel, β.one_apply]
  operator := 0
  operator_odd := by simp
  compact_commutator a := by
    change ((0 : B →L[𝕜] B) * standardLeft (φ a) - standardLeft (φ a) * 0) ∈ _
    simpa only [zero_mul, mul_zero, sub_zero] using (standardHilbertModule (𝕜 := 𝕜) (B := B)).compactOperators.zero_mem
  compact_square a := by
    have h := (standardHilbertModule (𝕜 := 𝕜) (B := B)).rankOne_mem_compact (φ a) 1
    change ((0 : B →L[𝕜] B) * 0 - 1) * standardLeft (φ a) ∈ _
    rw [zero_mul, zero_sub, neg_mul, one_mul, standardLeft_rankOne]
    exact Submodule.neg_mem _ h
  compact_adjoint a := by
    rw [star_zero]
    change ((0 : B →L[𝕜] B) - 0) * standardLeft (φ a) ∈ _
    rw [sub_zero, zero_mul]
    exact (standardHilbertModule (𝕜 := 𝕜) (B := B)).compactOperators.zero_mem
  compact_equivariance g a := by
    change ((standardEquivariantModule β).translateMap g 0 - 0) * standardLeft (φ a) ∈ _
    rw [map_zero, sub_zero, zero_mul]
    exact (standardHilbertModule (𝕜 := 𝕜) (B := B)).compactOperators.zero_mem

omit [CStarRing A] in
@[simp] theorem homomorphismCycle_operator : (homomorphismCycle β φ hn he).operator = 0 := rfl

end Bost.Analytic
