module

public import Definitions.Analytic.KasparovCycle

public import Bost.Analytic.HilbertModuleCompact
public import Bost.CrossedProduct.Basic
public import Mathlib.Algebra.Star.StarAlgHom

@[expose] public section

noncomputable section

namespace Bost.Analytic

universe w

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing B] [StarRing B]
    [CStarRing B] [NormedSpace 𝕜 B]

namespace EquivariantHilbertModule

variable {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)

@[simp] theorem act_inv (g : G) (x : E.hilbert.V) : E.act g (E.act g⁻¹ x) = x := by
  rw [← E.act_mul, mul_inv_cancel, E.act_one]

@[simp] theorem translateMap_apply (g : G) (T : E.hilbert.V →L[𝕜] E.hilbert.V) (x : E.hilbert.V) :
    E.translateMap g T x = E.act g (T (E.act g⁻¹ x)) := rfl

theorem translate_isAdjoint (g : G) {T S : E.hilbert.V →L[𝕜] E.hilbert.V}
    (h : E.hilbert.IsAdjoint T S) : E.hilbert.IsAdjoint (E.translateMap g T) (E.translateMap g S) := by
  intro x y
  simp only [E.translateMap_apply]
  calc
    _ = β g (E.hilbert.inner (T (E.act g⁻¹ x)) (E.act g⁻¹ y)) := by
      rw [← E.act_inner, E.act_inv]
    _ = β g (E.hilbert.inner (E.act g⁻¹ x) (S (E.act g⁻¹ y))) := congrArg (β g) (h _ _)
    _ = _ := by rw [← E.act_inner, E.act_inv]

theorem translate_rankOne (g : G) (x y : E.hilbert.V) :
    E.translateMap g (E.hilbert.rankOne x y) = E.hilbert.rankOne (E.act g x) (E.act g y) := by
  ext z
  rw [E.translateMap_apply, E.hilbert.rankOne_apply, E.act_right, E.hilbert.rankOne_apply]
  rw [← E.act_inner, E.act_inv]

theorem translate_mem_compact (g : G) {T : E.hilbert.V →L[𝕜] E.hilbert.V}
    (h : T ∈ E.hilbert.compactOperators) : E.translateMap g T ∈ E.hilbert.compactOperators :=
  E.hilbert.mapsTo_compact E.hilbert (E.translateMap g)
    (fun x y => by rw [E.translate_rankOne]; exact E.hilbert.rankOne_mem_compact _ _) h

variable [StarModule 𝕜 B]

@[simp] theorem translate_val (g : G) (T : E.hilbert.adjointable) :
    (E.translate g T).val = E.translateMap g T.val := rfl

end EquivariantHilbertModule

variable [StarModule 𝕜 B]

variable {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]

namespace KasparovCycle

variable {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)

def Degenerate : Prop :=
  (∀ a, c.operator.val * c.representation a = c.representation a * c.operator.val) ∧
  (∀ a, (c.operator.val * c.operator.val - 1) * c.representation a = 0) ∧
  (∀ a, (c.operator.val - (star c.operator).val) * c.representation a = 0) ∧
  (∀ g a, (c.E.translateMap g c.operator.val - c.operator.val) * c.representation a = 0)

variable {D : Type*} [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace 𝕜 D]
    {δ : IsometricAction 𝕜 G D}

omit [CStarRing A] [CStarRing D] in
theorem Degenerate.pullback {c : KasparovCycle α β} (h : c.Degenerate) (φ : D →⋆ₙₐ[𝕜] A)
    (hn : ∀ d, ‖φ d‖ ≤ ‖d‖) (he : ∀ g d, φ (δ g d) = α g (φ d)) :
    (c.pullback φ hn he).Degenerate :=
  ⟨fun d => h.1 (φ d), fun d => h.2.1 (φ d), fun d => h.2.2.1 (φ d), fun g d => h.2.2.2 g (φ d)⟩

end KasparovCycle

end Bost.Analytic
