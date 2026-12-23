module

public import Bost.Analytic.ClosedStarIdealQuotient
public import Mathlib.RingTheory.Congruence.Hom

@[expose] public section

noncomputable section

namespace OAI.Pureness.ClosedStarIdeal

variable {D R : Type*} [CStarAlgebra D] [CStarAlgebra R]
    (I : ClosedStarIdeal D) (J : ClosedStarIdeal R) (f : D →⋆ₐ[ℂ] R)
    (hf : ∀ x ∈ I.ideal, f x ∈ J.ideal)

local instance quotientTargetSpectralOrder : PartialOrder R := CStarAlgebra.spectralOrder R
local instance quotientTargetSpectralStarOrder : StarOrderedRing R := CStarAlgebra.spectralOrderedRing R

include hf in
theorem quotientKernel_le : I.ideal.ringCon ≤ RingCon.ker (J.quotientStarHom.comp f).toAlgHom.toRingHom := by
  intro x y hxy
  rw [TwoSidedIdeal.rel_iff] at hxy
  have h := J.quotientStarHom_eq_zero.mpr (hf _ hxy)
  change J.quotientStarHom (f x) = J.quotientStarHom (f y)
  rw [map_sub,map_sub] at h
  exact sub_eq_zero.mp h

def mapQuotient : I.Quotient →⋆ₐ[ℂ] J.Quotient where
  toAlgHom := I.ideal.ringCon.liftₐ (J.quotientStarHom.comp f).toAlgHom (quotientKernel_le I J f hf)
  map_star' z := by
    obtain ⟨x,rfl⟩ := I.quotientMap_surjective z
    change J.quotientStarHom (f (star x)) = star (J.quotientStarHom (f x))
    rw [map_star,map_star]

@[simp] theorem mapQuotient_apply (x : D) :
    I.mapQuotient J f hf (I.quotientStarHom x) = J.quotientStarHom (f x) := rfl

end OAI.Pureness.ClosedStarIdeal
