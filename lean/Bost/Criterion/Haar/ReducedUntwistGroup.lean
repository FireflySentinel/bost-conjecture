module

public import Bost.Criterion.Haar.ReducedMultiplierSupport

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

variable {B D H : Type*} [NonUnitalCStarAlgebra B] [CStarAlgebra D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (i : B →⋆ₙₐ[ℂ] D) (ρ : D →⋆ₙₐ[ℂ] (H →L[ℂ] H))
  (hL : ∀ (d : D) (b : B), ∃ b' : B, i b' = d*i b)
  {G : Type*} [Group G] (u : G →* D)

local instance groupSupportComplete : CompleteSpace ↥(multiplierSupport i ρ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem supportedGroup_mul_eq {t r : G} {a b : B} (h : u t * i a = i b * u r) :
    supportedGroup i ρ hL u t * ((supportedRepresentation i ρ hL).comp i) a =
      ((supportedRepresentation i ρ hL).comp i) b * supportedGroup i ρ hL u r := by
  change supportedRepresentation i ρ hL (u t) * supportedRepresentation i ρ hL (i a) =
    supportedRepresentation i ρ hL (i b) * supportedRepresentation i ρ hL (u r)
  rw [← map_mul,← map_mul,h]

end Bost.Criterion.Haar
