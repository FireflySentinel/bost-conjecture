module

public import Bost.Amenable.CompletelyPositiveLifting

@[expose] public noncomputable section

open OAI.WeakPureInfiniteness
open scoped CStarAlgebra ComplexOrder

namespace Bost.KK.Excision

open Bost.Amenable.HigsonKasparov.Lifting

universe u

theorem exists_square_lift {B C : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    [TopologicalSpace.SeparableSpace C]
    (hC : ∀ (_ : PartialOrder C) (_ : StarOrderedRing C), Nuclear C)
    (q : B →⋆ₙₐ[ℂ] C) (hq : Function.Surjective q) :
    ∃ ψ : C →L[ℂ] B, ‖ψ‖ ≤ 1 ∧ (∀ c, q (ψ c) = c) ∧
      ∀ g : C, ∃ h : B, ψ (star g * g) = star h * h := by
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  let : PartialOrder C := CStarAlgebra.spectralOrder C
  let : StarOrderedRing C := CStarAlgebra.spectralOrderedRing C
  obtain ⟨ψ, hψ, hn, hs⟩ := exists_completelyPositive_lift (hC inferInstance inferInstance) q hq
    (ContinuousLinearMap.id ℂ C)
    (completelyPositive_of_starHom (NonUnitalStarAlgHom.id ℂ C) _ fun _ => rfl)
    ContinuousLinearMap.norm_id_le
  refine ⟨ψ, hn, hs, fun g => ?_⟩
  have h : (0 : B) ≤ ψ (star g * g) := map_nonneg hψ.toMap (star_mul_self_nonneg g)
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h

end Bost.KK.Excision
