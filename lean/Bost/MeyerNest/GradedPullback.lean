module

public import Bost.Analytic.GradedKasparovProduct
public import Bost.Almost.GradedPullback

@[expose] public noncomputable section

namespace Bost.Analytic

variable {G H A B C : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  {α : IsometricAction ℂ H A} {β : IsometricAction ℂ H B} {γ : IsometricAction ℂ H C}

abbrev CoefficientGrading.pullbackGroup (κ : CoefficientGrading α) (q : G →* H) :
    CoefficientGrading (α.pullbackGroup q) :=
  κ.pullbackAs q _ (fun _ _ => rfl)

abbrev GradedKasparovCycle.pullbackGroup {κA : CoefficientGrading α} {κB : CoefficientGrading β}
    (c : GradedKasparovCycle κA κB) (q : G →* H) (hq : Continuous q) :
    GradedKasparovCycle (κA.pullbackGroup q) (κB.pullbackGroup q) :=
  c.pullbackAs q hq _ (fun _ _ => rfl) _ (fun _ _ => rfl)

theorem GradedProductWith.pullbackGroup {κ : CoefficientGrading β}
    {x : GradedKasparovCycle (CoefficientGrading.trivial α) κ}
    {y : GradedKasparovCycle κ (CoefficientGrading.trivial γ)}
    {z : ContinuousKasparovCycle α γ}
    {T : x.E.hilbert.V →L[ℂ] (y.E.hilbert.V →L[ℂ] z.E.hilbert.V)}
    (h : GradedProductWith κ x y z T) (q : G →* H) (hq : Continuous q) :
    GradedProductWith (κ.pullbackGroup q) (x.pullbackGroup q hq) (y.pullbackGroup q hq)
      (z.pullbackGroup q hq) T := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  exact ⟨h₁,h₂,h₃,h₄,fun g => h₅ (q g),h₆,h₇⟩

end Bost.Analytic
