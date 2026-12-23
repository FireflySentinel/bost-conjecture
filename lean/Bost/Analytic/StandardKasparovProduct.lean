module

public import Bost.Analytic.StandardKasparovCycle
public import OAI.Algebra.Finitistic.Tensor.BalancedTensor

@[expose] public section

noncomputable section

namespace Bost.Analytic.KasparovCycle

open ContinuousLinearMap
open OAI.LittleFinitistic

variable {𝕜 G B C : Type*} [RCLike 𝕜] [Group G]
  [NormedRing B] [NormedAlgebra 𝕜 B] [StarRing B] [CStarRing B] [CompleteSpace B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCycle β γ)

@[instance_reducible] def regularRightModule : Module Bᵐᵒᵖ B where
  smul b x := x * b.unop
  one_smul x := mul_one x
  mul_smul a b x := (mul_assoc x b.unop a.unop).symm
  smul_zero b := zero_mul b.unop
  smul_add b x y := add_mul x y b.unop
  add_smul a b x := mul_add x a.unop b.unop
  zero_smul x := mul_zero x

@[instance_reducible] def leftCoefficientModule (hunit : c.representation 1 = 1) : Module B c.E.hilbert.V where
  smul b x := c.representation b x
  one_smul x := by change c.representation 1 x = x; rw [hunit]; rfl
  mul_smul a b x := by change c.representation (a * b) x = _; rw [map_mul]; rfl
  smul_zero b := map_zero (c.representation b)
  smul_add b x y := map_add (c.representation b) x y
  add_smul a b x := by change c.representation (a + b) x = _; rw [map_add]; rfl
  zero_smul x := by change c.representation 0 x = 0; rw [map_zero]; rfl

variable (hunit : c.representation 1 = 1)

abbrev standardBalancedTensor :=
  letI : Module Bᵐᵒᵖ B := regularRightModule
  letI := c.leftCoefficientModule hunit
  BalancedTensor.Tensor 𝕜 B B c.E.hilbert.V

def standardTmul (b : B) (x : c.E.hilbert.V) : c.standardBalancedTensor hunit :=
  letI : Module Bᵐᵒᵖ B := regularRightModule
  letI := c.leftCoefficientModule hunit
  BalancedTensor.mk 𝕜 B B c.E.hilbert.V b x

def standardTensorEquiv : c.standardBalancedTensor hunit ≃ₗ[𝕜] c.E.hilbert.V := by
  letI : Module Bᵐᵒᵖ B := regularRightModule
  letI := c.leftCoefficientModule hunit
  let f : B →ₗ[𝕜] c.E.hilbert.V →ₗ[𝕜] c.E.hilbert.V :=
    { toFun := fun b => (c.representation b).toLinearMap
      map_add' := fun b d => by ext x; change c.representation (b + d) x = _; rw [map_add]; rfl
      map_smul' := fun r b => by ext x; change c.representation (r • b) x = _; rw [map_smul]; rfl }
  have hf : ∀ (b a : B) (x : c.E.hilbert.V), f (MulOpposite.op b • a) x = f a (b • x) := by
    intro b a x
    change c.representation (a * b) x = c.representation a (c.representation b x)
    rw [map_mul]
    rfl
  let L := BalancedTensor.lift f hf
  let R := BalancedTensor.mk 𝕜 B B c.E.hilbert.V 1
  have hL (b : B) (x : c.E.hilbert.V) : L (BalancedTensor.mk 𝕜 B B c.E.hilbert.V b x) =
      c.representation b x := rfl
  have hR : R.comp L = LinearMap.id := by
    apply BalancedTensor.ext
    intro b x
    change R (L (BalancedTensor.mk 𝕜 B B c.E.hilbert.V b x)) = _
    rw [hL]
    have h := BalancedTensor.balance (k := 𝕜) b (1 : B) x
    change BalancedTensor.mk 𝕜 B B c.E.hilbert.V (1 * b) x = R (c.representation b x) at h
    rw [one_mul] at h
    exact h.symm
  exact LinearEquiv.ofLinearMap L R (by
      ext x
      change L (BalancedTensor.mk 𝕜 B B c.E.hilbert.V 1 x) = x
      rw [hL, hunit]
      rfl) hR

omit [CStarRing B] [CompleteSpace B] [StarModule 𝕜 B] in
@[simp] theorem standardTensorEquiv_tmul (b : B) (x : c.E.hilbert.V) :
    c.standardTensorEquiv hunit (c.standardTmul hunit b x) = c.representation b x := rfl

omit [CStarRing B] [CompleteSpace B] [StarModule 𝕜 B] in
theorem standardTensor_inner (a b : B) (x y : c.E.hilbert.V) :
    c.E.hilbert.inner (c.standardTensorEquiv hunit (c.standardTmul hunit a x))
      (c.standardTensorEquiv hunit (c.standardTmul hunit b y)) =
    c.E.hilbert.inner x (c.representation (star a * b) y) := by
  rw [standardTensorEquiv_tmul, standardTensorEquiv_tmul, c.representation_star a, map_mul]
  rfl

omit [CStarRing B] [CompleteSpace B] [StarModule 𝕜 B] in
theorem standardTensor_right (a : B) (x : c.E.hilbert.V) (b : C) :
    c.standardTensorEquiv hunit (c.standardTmul hunit a (c.E.hilbert.right b x)) =
      c.E.hilbert.right b (c.standardTensorEquiv hunit (c.standardTmul hunit a x)) := by
  rw [standardTensorEquiv_tmul, standardTensorEquiv_tmul]
  exact (c.representation_star a).rightLinear x b

omit [CStarRing B] [CompleteSpace B] [StarModule 𝕜 B] in
theorem standardTensor_equivariant (g : G) (a : B) (x : c.E.hilbert.V) :
    c.standardTensorEquiv hunit (c.standardTmul hunit (β g a) (c.E.act g x)) =
      c.E.act g (c.standardTensorEquiv hunit (c.standardTmul hunit a x)) := by
  rw [standardTensorEquiv_tmul, standardTensorEquiv_tmul, ← c.representation_equivariant]
  rw [c.E.translateMap_apply, ← c.E.act_mul, inv_mul_cancel, c.E.act_one]

omit [CStarRing B] [CompleteSpace B] [StarModule 𝕜 B] in
theorem standardProduct_connection (b : B) :
    (c.representation b * c.operator.val - c.operator.val * c.representation b) ∈
      c.E.hilbert.compactOperators ∧
    (c.operator.val * c.representation (star b) - c.representation (star b) * c.operator.val) ∈
      c.E.hilbert.compactOperators :=
  ⟨by simpa only [neg_sub] using c.E.hilbert.compactOperators.neg_mem (c.compact_commutator b),
    c.compact_commutator (star b)⟩

variable [β.PreservesStar]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {α : IsometricAction 𝕜 G A} (φ : A →⋆ₙₐ[𝕜] B)
  (hn : ∀ a, ‖φ a‖ ≤ ‖a‖) (he : ∀ g a, φ (α g a) = β g (φ a))

omit [CStarRing B] [CompleteSpace B] [StarModule 𝕜 B] [β.PreservesStar] [CStarRing A] in
theorem standardProduct_positivity (a : A) :
    let F₁ := c.representation (φ a) * (0 : c.E.hilbert.V →L[𝕜] c.E.hilbert.V)
    let F : c.E.hilbert.V →L[𝕜] c.E.hilbert.V := (c.pullback φ hn he).operator.val
    let P := c.representation (φ a)
    P * (F₁ * F + F * F₁) * c.representation (star (φ a)) = 0 := by
  change c.representation (φ a) *
    ((c.representation (φ a) * 0) * c.operator.val + c.operator.val * (c.representation (φ a) * 0)) *
      c.representation (star (φ a)) = 0
  simp

end Bost.Analytic.KasparovCycle
