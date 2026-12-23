module

public import Bost.Analytic.ClosedStarIdealQuotient
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Asymptotic

open OAI.Pureness

variable {D E : Type*} [CStarAlgebra D] [CStarAlgebra E] [PartialOrder D] [StarOrderedRing D]
  [PartialOrder E] [StarOrderedRing E]

theorem exists_mem_of_quotient_approximation (I : ClosedStarIdeal D) (K : ClosedStarIdeal E)
    (inc : D →⋆ₐ[ℂ] E) (hinc : ∀ x, inc x ∈ K.ideal ↔ x ∈ I.ideal) (S : Set D)
    (hS : IsClosed (I.quotientStarHom '' S)) (y : K.Quotient)
    (h : ∀ ε > (0 : ℝ), ∃ w ∈ S, ‖y - K.quotientStarHom (inc w)‖ < ε) :
    ∃ z ∈ S, K.quotientStarHom (inc z) = y := by
  have hs : Function.Surjective I.quotientStarHom := I.quotientMap_surjective
  have hwd (x z : D) (h : I.quotientStarHom x = I.quotientStarHom z) :
      K.quotientStarHom (inc x) = K.quotientStarHom (inc z) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, K.quotientStarHom_eq_zero, hinc,
      ← I.quotientStarHom_eq_zero, map_sub, h, sub_self]
  let r := Function.surjInv hs
  have hr (z) : I.quotientStarHom (r z) = z := Function.surjInv_eq hs z
  have hj (x : D) : K.quotientStarHom (inc (r (I.quotientStarHom x))) =
      K.quotientStarHom (inc x) := hwd _ _ (hr _)
  obtain ⟨j, hj⟩ : ∃ j : I.Quotient →⋆ₙₐ[ℂ] K.Quotient,
      ∀ x, j (I.quotientStarHom x) = K.quotientStarHom (inc x) := by
    refine ⟨{ toFun := fun z => K.quotientStarHom (inc (r z))
              map_smul' := fun c z => ?_
              map_zero' := ?_
              map_add' := fun a b => ?_
              map_mul' := fun a b => ?_
              map_star' := fun z => ?_ }, hj⟩
    · obtain ⟨x, rfl⟩ := hs z
      change K.quotientStarHom (inc (r (c • I.quotientStarHom x))) =
        c • K.quotientStarHom (inc (r (I.quotientStarHom x)))
      rw [← map_smul I.quotientStarHom, hj, hj, map_smul inc, map_smul K.quotientStarHom]
    · change K.quotientStarHom (inc (r 0)) = 0
      rw [← map_zero I.quotientStarHom, hj, map_zero inc, map_zero K.quotientStarHom]
    · obtain ⟨x, rfl⟩ := hs a
      obtain ⟨z, rfl⟩ := hs b
      change K.quotientStarHom (inc (r (I.quotientStarHom x + I.quotientStarHom z))) =
        K.quotientStarHom (inc (r (I.quotientStarHom x))) +
          K.quotientStarHom (inc (r (I.quotientStarHom z)))
      rw [← map_add I.quotientStarHom, hj, hj, hj, map_add inc, map_add K.quotientStarHom]
    · obtain ⟨x, rfl⟩ := hs a
      obtain ⟨z, rfl⟩ := hs b
      change K.quotientStarHom (inc (r (I.quotientStarHom x * I.quotientStarHom z))) =
        K.quotientStarHom (inc (r (I.quotientStarHom x))) *
          K.quotientStarHom (inc (r (I.quotientStarHom z)))
      rw [← map_mul I.quotientStarHom, hj, hj, hj, map_mul inc, map_mul K.quotientStarHom]
    · obtain ⟨x, rfl⟩ := hs z
      rw [← map_star I.quotientStarHom, hj, hj, map_star inc, map_star K.quotientStarHom]
  have hjinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).mpr fun z hz => ?_
    obtain ⟨x, rfl⟩ := hs z
    rw [hj, K.quotientStarHom_eq_zero, hinc] at hz
    exact I.quotientStarHom_eq_zero.mpr hz
  have hjn (z : I.Quotient) : ‖j z‖ = ‖z‖ := NonUnitalStarAlgHom.norm_map j hjinj z
  have hclosed : IsClosed (j '' (I.quotientStarHom '' S)) :=
    (AddMonoidHomClass.isometry_of_norm j hjn).isClosedEmbedding.isClosedMap _ hS
  have hmem : y ∈ j '' (I.quotientStarHom '' S) := by
    refine hclosed.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    obtain ⟨w, hw, hwε⟩ := h ε hε
    exact ⟨j (I.quotientStarHom w), ⟨_, ⟨w, hw, rfl⟩, rfl⟩, by rwa [dist_eq_norm, hj]⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hmem
  exact ⟨z, hz, (hj z).symm.trans he⟩

end Bost.Asymptotic
