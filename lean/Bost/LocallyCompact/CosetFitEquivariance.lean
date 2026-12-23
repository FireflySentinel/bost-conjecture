module

public import Bost.LocallyCompact.CosetEntropyCritical
public import Bost.LocallyCompact.CosetScoreTable

@[expose] public section

noncomputable section
open Set

namespace Bost.LocallyCompact

variable {I J I' J' : Type*} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [Nonempty I] [Nonempty J] [Nonempty I'] [Nonempty J']

theorem entropyMinimizer_comp_equiv {Λ : ℝ} (hΛ : 0 < Λ)
    (e : I ≃ I') (f : J ≃ J')
    (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (T' : (J' → ℝ) →ₗ[ℝ] (I' → ℝ))
    (hT : ∀ q : J → ℝ, T' (q ∘ f.symm) = T q ∘ e.symm) (p : I → ℝ) :
    entropyMinimizer Λ T' (p ∘ e.symm) = entropyMinimizer Λ T p ∘ f.symm := by
  have hsimplex : ∀ q : J → ℝ, q ∈ probabilityWeights J ↔ q ∘ f.symm ∈ probabilityWeights J' := by
    intro q
    constructor
    · intro hq
      exact ⟨fun j => hq.1 (f.symm j), (f.symm.sum_comp q).trans hq.2⟩
    · intro hq
      refine ⟨fun j => ?_, (f.symm.sum_comp q).symm.trans hq.2⟩
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hq.1 (f j)
  have hobj (q : J → ℝ) :
      entropicObjective Λ T' (p ∘ e.symm) (q ∘ f.symm) = entropicObjective Λ T p q := by
    simp only [entropicObjective,hT,softMaximum,negativeEntropy,Pi.sub_apply,Function.comp_apply]
    rw [e.symm.sum_comp (fun i => Real.exp (Λ*(T q i-p i))+Real.exp (-Λ*(T q i-p i))),
      f.symm.sum_comp (fun j => q j*Real.log (q j))]
  let Q := entropyMinimizer Λ T p
  let Q' := entropyMinimizer Λ T' (p ∘ e.symm)
  have hm : IsMinOn (entropicObjective Λ T' (p ∘ e.symm)) (probabilityWeights J') (Q ∘ f.symm) := by
    intro q hq
    have he : (q ∘ f) ∘ f.symm = q := by ext j; simp
    have hq' : q ∘ f ∈ probabilityWeights J := (hsimplex (q ∘ f)).mpr (by simpa only [he] using hq)
    change entropicObjective Λ T' (p ∘ e.symm) (Q ∘ f.symm) ≤ entropicObjective Λ T' (p ∘ e.symm) q
    rw [hobj Q, ← he, hobj (q ∘ f)]
    exact entropyMinimizer_isMinOn Λ T p hq'
  exact (strictConvexOn_entropicObjective hΛ T' (p ∘ e.symm)).eq_of_isMinOn
    (entropyMinimizer_isMinOn Λ T' (p ∘ e.symm)) hm (entropyMinimizer_mem Λ T' (p ∘ e.symm))
    ((hsimplex Q).mp (entropyMinimizer_mem Λ T p))

theorem entropyMinimizer_scoreTable_error {X : Type*} [PseudoMetricSpace X]
    {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ) (P : X →₀ ℝ)
    (hn : ∀ x, 0 ≤ P x) (hP : P.sum (fun _ p => p) = 1)
    (z : X) (F C : Finset X) [Nonempty F]
    (hF : ∀ y ∈ F, dist y z < 4*r) (hC : ∀ x, dist x z < 6*r → x ∈ C) :
    let p := fun y : F => centreScore r P y.val
    let Q := entropyMinimizer Λ (scoreTable r F C) p
    ∀ y : F, |scoreTable r F C Q y - p y| ≤
      (Real.log (2*Fintype.card F) + Real.log (Fintype.card (Option C)))/Λ := by
  obtain ⟨q,hq,hm,he⟩ := exists_cosetScore_fit hr hΛ P hn hP z F C hF hC
  let p := fun y : F => centreScore r P y.val
  have hq' : entropyMinimizer Λ (scoreTable r F C) p = q :=
    (strictConvexOn_entropicObjective hΛ _ _).eq_of_isMinOn
      (entropyMinimizer_isMinOn Λ (scoreTable r F C) p) hm (entropyMinimizer_mem Λ (scoreTable r F C) p) hq
  simpa only [p,hq'] using he

end Bost.LocallyCompact
