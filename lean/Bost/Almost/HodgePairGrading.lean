module

public import Bost.Almost.HodgePairCommutation

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T) (Γ : E →L[ℂ] E)
    (hΓ : ∀ x : E, x ∈ T.domain → Γ x ∈ T.domain ∧ tot T (Γ x) = -Γ (tot T x))
    (hSA : IsSelfAdjoint Γ)

local notation "P" => kernelProjection hT
local notation "R" => res hT

include hΓ hSA in
theorem phaseGraphWeight_commute_grading : Commute (phaseGraphWeight hT) Γ := by
  have hR := res_commute_of_anticommute hT Γ hΓ
  have hP := kernelProjection_commute_of_anticommute hT Γ hΓ hSA
  exact (hR.cfcₙ_nnreal NNReal.sqrt).mul_left ((hR.sub_left hP).cfc_real _)

include hΓ hSA in
theorem hodgePairWeight_commute_grading : Commute (P+phaseGraphWeight hT*(1-P)) Γ := by
  have hP := kernelProjection_commute_of_anticommute hT Γ hΓ hSA
  exact hP.add_left ((phaseGraphWeight_commute_grading hT Γ hΓ hSA).mul_left ((Commute.one_left Γ).sub_left hP))

end Bost.Lafforgue.Dirac
