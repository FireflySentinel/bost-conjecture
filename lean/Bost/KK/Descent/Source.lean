module

public import Bost.KK.Relations
public import Bost.KK.Homomorphism

@[expose] public section

noncomputable section
open TopologicalSpace

namespace Bost.Analytic.KasparovCycle

variable {𝕜 G A B C : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {α : IsometricAction 𝕜 G A} (β : IsometricAction 𝕜 G B) [β.PreservesStar]
  {γ : IsometricAction 𝕜 G C}
  (φ : A →⋆ₙₐ[𝕜] B) (hn : ∀ a, ‖φ a‖ ≤ ‖a‖) (he : ∀ g a, φ (α g a) = β g (φ a)) [SeparableSpace B]
  (hB : ∀ b : B, b ∈ closure (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * star p.2) : Set B))

def representationCLM (c : KasparovCycle β γ) :
    B →L[𝕜] (c.E.hilbert.V →L[𝕜] c.E.hilbert.V) :=
  LinearMap.mkContinuous
    { toFun := c.representation
      map_add' := map_add c.representation
      map_smul' := map_smul c.representation } 1
    (fun b => by rw [one_mul]; exact c.representation_bound b)

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [β.PreservesStar] [SeparableSpace B] in
theorem representationCLM_apply (c : KasparovCycle β γ) (b : B) :
    representationCLM β c b = c.representation b := rfl

omit [CStarRing A] in
theorem isKasparovProduct_selfHomomorphismCycle_pullback (c : KasparovCycle β γ)
    (hc : star c.operator = c.operator)
    (hess : Dense (Submodule.span 𝕜
      (Set.range fun p : B × c.E.hilbert.V => c.representation p.1 p.2) : Set c.E.hilbert.V)) :
    IsKasparovProduct (selfHomomorphismCycle β φ hn he hB) c (c.pullback φ hn he) := by
  refine ⟨star_zero _, hc, hc, representationCLM β c, ?_, hess, ?_, ?_, ?_, ?_, ?_⟩
  · intro e e' η η'
    change B at e e'
    change c.E.hilbert.inner (c.representation e η) (c.representation e' η') =
      c.E.hilbert.inner η (c.representation (star e * e') η')
    rw [c.representation_star e η (c.representation e' η'), map_mul]
    rfl
  · intro a e η
    change B at e
    change c.representation (φ a) (c.representation e η) = c.representation (φ a * e) η
    rw [map_mul]
    rfl
  · intro e η
    change c.grading.val (c.representation e η) = c.representation e (c.grading.val η)
    exact congrArg (fun T : c.E.hilbert.V →L[𝕜] c.E.hilbert.V => T η) (c.representation_even e)
  · intro g e η
    change c.E.act g (c.representation e η) = c.representation (β g e) (c.E.act g η)
    rw [← c.representation_equivariant g e, EquivariantHilbertModule.translateMap_apply,
      ← c.E.act_mul, inv_mul_cancel, c.E.act_one]
  · intro e
    have h := c.compact_commutator e
    have h' : c.representation e * c.operator.val - c.operator.val * c.representation e ∈
        c.E.hilbert.compactOperators := by
      rw [← neg_sub]
      exact Submodule.neg_mem _ h
    have hm := HilbertModule.comp_compact_mem_mixedCompact c.E.hilbert c.E.hilbert
      (ContinuousLinearMap.id 𝕜 _) (fun _ _ => rfl) h'
    rw [ContinuousLinearMap.id_comp] at hm
    change (c.representation e).comp c.operator.val -
      c.operator.val.comp (c.representation e) ∈ _
    exact hm
  · refine ⟨0, fun e η => ?_, fun a => ⟨0, Submodule.zero_mem _, fun v => ⟨0, ?_⟩⟩⟩
    · change B at e
      change (0 : c.E.hilbert.V) = c.representation (0 : B) η
      rw [map_zero, zero_apply]
    · change c.E.hilbert.inner v
        ((c.representation (φ a) * ((0 : c.E.hilbert.V →L[𝕜] c.E.hilbert.V) * c.operator.val +
          c.operator.val * 0) * c.representation (φ (star a)) + 0) v) = star 0 * 0
      simp only [zero_mul, mul_zero, add_zero, star_zero]
      exact c.E.hilbert.inner_zero_right v

end Bost.Analytic.KasparovCycle
