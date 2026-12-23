module

public import Bost.Almost.HodgePairGrading

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (Γ : E →L[ℂ] E) (hΓ : IsSelfAdjoint Γ)
    (hG : ∀ x ∈ pker d, Γ x ∈ pker d)

local notation "K" => differentialKernelProjection hc

include hG hΓ in
theorem differentialKernelProjection_commute_grading : Commute K Γ := by
  have h : K*Γ*K=Γ*K := by
    apply ContinuousLinearMap.ext
    intro x
    exact differentialKernelProjection_on hc (hG _ (differentialKernelProjection_mem hc x))
  have hs := congrArg star h
  simp only [star_mul,(differentialKernelProjection_selfAdjoint hc).star_eq,hΓ.star_eq] at hs
  rw [← mul_assoc] at hs
  exact hs.symm.trans h

variable (hd : Dense (d.domain : Set E))
    (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩=0)
    (hT : IsSelfAdjoint (d+d†))
    (hA : ∀ x : E, x ∈ (d+d†).domain → Γ x ∈ (d+d†).domain ∧ tot (d+d†) (Γ x)= -Γ (tot (d+d†) x))

include hΓ hG hA in
theorem hodgeGraphWeight_commute_grading : Commute (K+phaseGraphWeight hT*(1-K)) Γ := by
  have hK := differentialKernelProjection_commute_grading hc Γ hΓ hG
  have hW := phaseGraphWeight_commute_grading hT Γ hA hΓ
  exact hK.add_left (hW.mul_left ((Commute.one_left Γ).sub_left hK))

end Bost.Lafforgue.Dirac
