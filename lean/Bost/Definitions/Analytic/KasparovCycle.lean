module

public import Definitions.Analytic.HilbertModuleCompact
public import Definitions.CrossedProduct.Basic

@[expose] public section

noncomputable section

namespace Bost.Analytic

universe w

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing B] [StarRing B]
    [CStarRing B] [NormedSpace 𝕜 B]

structure EquivariantHilbertModule (β : IsometricAction 𝕜 G B) where
  hilbert : HilbertModule.{_, _, w} 𝕜 B
  act : G → hilbert.V ≃ₗᵢ[𝕜] hilbert.V
  act_one (x : hilbert.V) : act 1 x = x
  act_mul (g h : G) (x : hilbert.V) : act (g * h) x = act g (act h x)
  act_right (g : G) (x : hilbert.V) (b : B) :
    act g (hilbert.right b x) = hilbert.right (β g b) (act g x)
  act_inner (g : G) (x y : hilbert.V) :
    hilbert.inner (act g x) (act g y) = β g (hilbert.inner x y)

namespace EquivariantHilbertModule

variable {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)

def translateMap (g : G) :
    (E.hilbert.V →L[𝕜] E.hilbert.V) →L[𝕜] (E.hilbert.V →L[𝕜] E.hilbert.V) :=
  (ContinuousLinearMap.mul 𝕜 _ (E.act g).toLinearIsometry.toContinuousLinearMap).comp
    ((ContinuousLinearMap.mul 𝕜 _).flip (E.act g⁻¹).toLinearIsometry.toContinuousLinearMap)

variable [StarModule 𝕜 B]

def translate (g : G) (T : E.hilbert.adjointable) : E.hilbert.adjointable :=
  ⟨E.translateMap g T.val, E.translateMap g (star T).val, by
    intro x y
    have hinv (v : E.hilbert.V) : E.act g (E.act g⁻¹ v) = v := by
      rw [← E.act_mul, mul_inv_cancel, E.act_one]
    have h : E.hilbert.IsAdjoint T.val (star T).val := T.property.choose_spec
    change E.hilbert.inner (E.act g (T.val (E.act g⁻¹ x))) y =
      E.hilbert.inner x (E.act g ((star T).val (E.act g⁻¹ y)))
    calc
      _ = β g (E.hilbert.inner (T.val (E.act g⁻¹ x)) (E.act g⁻¹ y)) := by
        rw [← E.act_inner, hinv]
      _ = β g (E.hilbert.inner (E.act g⁻¹ x) ((star T).val (E.act g⁻¹ y))) :=
        congrArg (β g) (h _ _)
      _ = _ := by rw [← E.act_inner, hinv]⟩

end EquivariantHilbertModule

variable [StarModule 𝕜 B]

def HilbertModule.CountablyGenerated (M : HilbertModule 𝕜 B) : Prop :=
  ∃ x : ℕ → M.V, Dense
    (Submodule.span 𝕜 {z : M.V | ∃ n b, M.right b (x n) = z} : Set M.V)

variable {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]

structure KasparovCycle (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B) where
  E : EquivariantHilbertModule.{w} β
  countablyGenerated : E.hilbert.CountablyGenerated
  grading : E.hilbert.adjointable
  grading_star : star grading = grading
  grading_square : grading * grading = 1
  grading_equivariant (g : G) : E.translate g grading = grading
  representation : A →ₙₐ[𝕜] (E.hilbert.V →L[𝕜] E.hilbert.V)
  representation_star (a : A) : E.hilbert.IsAdjoint (representation a) (representation (star a))
  representation_bound (a : A) : ‖representation a‖ ≤ ‖a‖
  representation_even (a : A) : grading.val * representation a = representation a * grading.val
  representation_equivariant (g : G) (a : A) : E.translateMap g (representation a) = representation (α g a)
  operator : E.hilbert.adjointable
  operator_odd : grading * operator = -(operator * grading)
  compact_commutator (a : A) :
    (operator.val * representation a - representation a * operator.val) ∈ E.hilbert.compactOperators
  compact_square (a : A) :
    ((operator.val * operator.val - 1) * representation a) ∈ E.hilbert.compactOperators
  compact_adjoint (a : A) :
    ((operator.val - (star operator).val) * representation a) ∈ E.hilbert.compactOperators
  compact_equivariance (g : G) (a : A) :
    ((E.translateMap g operator.val - operator.val) * representation a) ∈ E.hilbert.compactOperators

namespace KasparovCycle

variable {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)

variable {D : Type*} [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace 𝕜 D]
    {δ : IsometricAction 𝕜 G D}

def pullback (φ : D →⋆ₙₐ[𝕜] A) (hn : ∀ d, ‖φ d‖ ≤ ‖d‖)
    (he : ∀ g d, φ (δ g d) = α g (φ d)) : KasparovCycle δ β where
  E := c.E
  countablyGenerated := c.countablyGenerated
  grading := c.grading
  grading_star := c.grading_star
  grading_square := c.grading_square
  grading_equivariant := c.grading_equivariant
  representation := c.representation.comp φ.toNonUnitalAlgHom
  representation_star d := by
    change c.E.hilbert.IsAdjoint (c.representation (φ d)) (c.representation (φ (star d)))
    rw [map_star]
    exact c.representation_star (φ d)
  representation_bound d := (c.representation_bound (φ d)).trans (hn d)
  representation_even d := c.representation_even (φ d)
  representation_equivariant g d := by
    change c.E.translateMap g (c.representation (φ d)) = c.representation (φ (δ g d))
    rw [c.representation_equivariant, he]
  operator := c.operator
  operator_odd := c.operator_odd
  compact_commutator d := c.compact_commutator (φ d)
  compact_square d := c.compact_square (φ d)
  compact_adjoint d := c.compact_adjoint (φ d)
  compact_equivariance g d := c.compact_equivariance g (φ d)

end KasparovCycle

end Bost.Analytic
