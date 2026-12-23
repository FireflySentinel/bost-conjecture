module

public import Bost.LocallyCompact.RegularBanachPair
public import Bost.LocallyCompact.WeightedBanachDefects

@[expose] public section

noncomputable section
open ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.LocallyCompact

variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [CompleteSpace A] (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]

def coefficientLinearEquiv (g : G) : A ≃L[𝕜] A where
  toLinearEquiv :=
    { toFun := α g
      invFun := α g⁻¹
      left_inv a := by rw [← α.mul_apply, inv_mul_cancel, α.one_apply]
      right_inv a := by rw [← α.mul_apply, mul_inv_cancel, α.one_apply]
      map_add' := map_add (α g)
      map_smul' := α.map_smul g }
  continuous_toFun := α.continuous g
  continuous_invFun := α.continuous g⁻¹

def coefficientWeightedAction (L : ContinuousLength G) : WeightedAction (𝕜 := 𝕜) L A where
  action :=
    { toFun := coefficientLinearEquiv α
      map_one' := ContinuousLinearEquiv.ext (funext fun a => α.one_apply a)
      map_mul' g h := ContinuousLinearEquiv.ext (funext fun a => α.mul_apply g h a) }
  continuous_orbit a := IsometricAction.StronglyContinuous.continuous_orbit (α := α) a
  growth g a := by
    change ‖α g a‖ ≤ L.weight g * ‖a‖
    rw [α.norm_apply]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (L.nonneg g))

def regularPairGroupAction (L : ContinuousLength G) :
    WeightedBanachPairAction L (regularPair 𝕜 A) α.toMonoidHom where
  leftAction := coefficientWeightedAction α L
  rightAction := coefficientWeightedAction α L
  left_compatible g a x := map_mul (α g) a x
  right_compatible g a x := map_mul (α g) x a
  pairing_compatible g x y := (map_mul (α g) x y).symm

def regularCoefficientRepresentation : A →ₙₐ[𝕜] (A →L[𝕜] A) where
  toFun := ContinuousLinearMap.mul 𝕜 A
  map_zero' := map_zero (ContinuousLinearMap.mul 𝕜 A)
  map_add' := map_add (ContinuousLinearMap.mul 𝕜 A)
  map_smul' := map_smul (ContinuousLinearMap.mul 𝕜 A)
  map_mul' a b := ContinuousLinearMap.ext fun x => mul_assoc a b x

def regularWeightedCovariance (L : ContinuousLength G) :
    WeightedPairedCovariance α α L (regularPair 𝕜 A) where
  group := regularPairGroupAction α L
  right :=
    { action := coefficientWeightedAction α L
      representation := regularCoefficientRepresentation
      representation_bound a := opNorm_le_bound _ (norm_nonneg a) (norm_mul_le a)
      covariant g a x := map_mul (α g) a x }
  right_group := rfl
  left := (ContinuousLinearMap.mul 𝕜 A).flip
  left_bound a := opNorm_le_bound _ (norm_nonneg a) fun x => by
    change ‖x * a‖ ≤ ‖a‖ * ‖x‖
    rw [mul_comm]
    exact norm_mul_le x a
  left_mul a b x := (mul_assoc x a b).symm
  left_covariance g a x := map_mul (α g) x a
  module_operator a := ⟨fun b x => mul_assoc b x a, fun b x => (mul_assoc a x b).symm, fun x y => mul_assoc x a y⟩

@[simp] theorem regularWeightedCovariance_sourceOperator (L : ContinuousLength G) (a : A) :
    (regularWeightedCovariance α L).sourceOperator a = regularOperator 𝕜 A a := rfl

theorem regularWeightedCovariance_zero_squareDefect (L : ContinuousLength G)
    (hApprox : ∀ (b : A) {ε : ℝ}, 0 < ε → ∃ e : A, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε)
    (a : A) :
    composeOperator
      (composeOperator (0 : (regularPair 𝕜 A).Operator) 0 -
        (ContinuousLinearMap.id 𝕜 A, ContinuousLinearMap.id 𝕜 A))
      ((regularWeightedCovariance α L).sourceOperator a) ∈ (regularPair 𝕜 A).compactOperators := by
  have h : composeOperator
      (composeOperator (0 : (regularPair 𝕜 A).Operator) 0 -
        (ContinuousLinearMap.id 𝕜 A, ContinuousLinearMap.id 𝕜 A))
      ((regularWeightedCovariance α L).sourceOperator a) = -regularOperator 𝕜 A a := by
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x <;>
      simp [composeOperator, regularWeightedCovariance_sourceOperator, mul_apply_eq_comp]
  rw [h]
  exact (regularPair 𝕜 A).compactOperators.neg_mem (regularOperator_mem_compact 𝕜 A hApprox a)

end Bost.LocallyCompact
