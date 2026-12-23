module

public import Bost.KK.Homomorphism
public import Bost.KK.Unit
public import Bost.KK.Descent.Amplify
public import Bost.KK.Descent.PushWitness

@[expose] public noncomputable section

namespace Bost.KK.Factorization

open Analytic Statement

variable {𝕜 : Type} [RCLike 𝕜] {G A B C : Type*} [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  [γ.PreservesStar] [TopologicalSpace.SeparableSpace C]

omit [CStarRing A] in
theorem pushWitnessProduct (c : KasparovCycle α β) (f : B →⋆ₙₐ[𝕜] C)
    (hf : ∀ b, ‖f b‖ ≤ ‖b‖) (he : ∀ g b, f (β g b) = γ g (f b))
    (hC : ∀ b : C, b ∈ closure (Submodule.span 𝕜 (Set.range fun p : C × C => p.1 * star p.2) : Set C))
    (z : KasparovCycle α γ) (hc : star c.operator = c.operator) (hz : star z.operator = z.operator)
    (h : KasparovCycle.PushWitness c f z) :
    KasparovCycle.IsKasparovProduct c (selfHomomorphismCycle γ f hf he hC) z := by
  refine ⟨hc, star_zero _, hz, h.T, h.inner, h.dense, h.rep, h.grading, h.act, ?_, z.operator,
    h.operator, fun a => ⟨0, Submodule.zero_mem _, fun v => ?_⟩⟩
  · intro e
    have hT : ∀ e, h.T e ∈ (selfHilbertModule (𝕜 := 𝕜) (B := C)).mixedCompactOperators z.E.hilbert := by
      obtain ⟨x, hx⟩ := c.countablyGenerated
      let K := (selfHilbertModule (𝕜 := 𝕜) (B := C)).mixedCompactOperators z.E.hilbert
      let L := h.T
      have hle : Submodule.span 𝕜 {w | ∃ n b, c.E.hilbert.right b (x n) = w} ≤
          K.comap L.toLinearMap := by
        apply Submodule.span_le.mpr
        rintro _ ⟨n, b, rfl⟩
        change L (c.E.hilbert.right b (x n)) ∈ K
        have he : L (c.E.hilbert.right b (x n)) = z.E.hilbert.right.flip (L (x n) (f b)) := by
          ext a
          rw [Amplify.T_balanced h.inner h.dense, h.right]
          rfl
        rw [he]
        exact z.right_mem_mixedCompact _
      exact fun e => closure_minimal (fun w hw => hle hw)
        ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) (hx e)
    have he : z.operator.val.comp (h.T (c.grading.val e)) = h.T (c.operator.val (c.grading.val e)) :=
      ContinuousLinearMap.ext fun a => h.operator _ a
    change (h.T e).comp (0 : C →L[𝕜] C) -
      z.operator.val.comp (h.T (c.grading.val e)) ∈ _
    rw [ContinuousLinearMap.comp_zero, zero_sub, he]
    exact Submodule.neg_mem _ (hT _)
  · have hv : ∀ y, z.E.hilbert.inner v (z.representation a y) =
        z.E.hilbert.inner (z.representation (star a) v) y := by
      intro y
      have he := z.representation_star (star a) v y
      rw [star_star] at he
      exact he.symm
    have hS : ∀ w, z.E.hilbert.inner w (z.operator.val (z.operator.val w)) =
        z.E.hilbert.inner (z.operator.val w) (z.operator.val w) := by
      intro w
      have he := z.E.hilbert.isAdjoint_star z.operator w (z.operator.val w)
      rw [hz] at he
      exact he.symm
    obtain ⟨b, hb⟩ := z.E.hilbert.inner_positive (z.operator.val (z.representation (star a) v))
    have hp : RealCStar.IsPos (((2 : ℝ) : 𝕜) • (star b * b)) :=
      (RealCStar.isPos_star_mul_self b).smul_real (by norm_num)
    obtain ⟨b', hb'⟩ := hp
    refine ⟨b', ?_⟩
    change z.E.hilbert.inner v (z.representation a
      (z.operator.val (z.operator.val (z.representation (star a) v)) +
        z.operator.val (z.operator.val (z.representation (star a) v))) + 0) = _
    rw [add_zero, hv, z.E.hilbert.inner_add, hS, hb, ← hb', RCLike.ofReal_ofNat, two_smul]

end Bost.KK.Factorization
