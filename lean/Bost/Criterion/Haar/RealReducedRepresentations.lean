module

public import Bost.Statement.Reduced
public import Bost.Criterion.Haar.RealHilbertComplexification
public import Bost.LocallyCompact.UniversalReducedCrossedProduct
public import Bost.KK.Existence.ComplexAction

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Complex

namespace Bost.Criterion.Haar

open LocallyCompact Statement KK.Existence RealHilbertComplexification


universe u v

section Extend

variable {A B H : Type*} [NonUnitalNormedRing A] [StarRing A] [NormedSpace ℝ A]
  [NonUnitalCStarAlgebra B] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (R : RealForm A B) (π : A →⋆ₙₐ[ℝ] (H →L[ℝ] H))

local notation "P" => (extendHom (H := H))

theorem complexRepLiftData : RealForm.LiftData (fun a : A => P (π a)) where
  map_add a b := by rw [map_add,map_add]
  map_smul r a := by rw [map_smul,map_smul]; rfl
  map_mul a b := by rw [map_mul,map_mul]

def complexRep : B →⋆ₙₐ[ℂ] (Cx H →L[ℂ] Cx H) where
  toNonUnitalAlgHom := R.lift (complexRepLiftData π)
  map_star' x := R.lift_star (complexRepLiftData π) (fun a => by rw [map_star,map_star]) x

theorem complexRep_incl (a : A) : complexRep R π (R.ι a) = P (π a) := R.lift_ι (complexRepLiftData π) a

theorem complexRep_intertwine (a : A) (x : H) :
    realEmbedding (π a x) = complexRep R π (R.ι a) (realEmbedding x) := by
  rw [complexRep_incl]
  change Cx.mk (π a x) 0 = extendCLM (π a) (Cx.mk x 0)
  rw [extendCLM_apply,map_zero]

end Extend

section Restrict

variable {A B K : Type*} [NonUnitalNormedRing A] [StarRing A] [NormedSpace ℝ A]
  [NonUnitalCStarAlgebra B] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (R : RealForm A B) (π : B →⋆ₙₐ[ℂ] (K →L[ℂ] K))

local instance : InnerProductSpace ℝ K := InnerProductSpace.complexToReal

def restrictedRep : A →⋆ₙₐ[ℝ] (K →L[ℝ] K) where
  toFun a := restrictHom (π (R.ι a))
  map_zero' := by rw [map_zero,map_zero,map_zero]
  map_add' a b := by rw [map_add,map_add,map_add]
  map_mul' a b := by rw [map_mul,map_mul,map_mul]
  map_smul' r a := by rw [map_smul,RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,← RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]; rfl
  map_star' a := by rw [map_star,map_star,map_star]

theorem restrictedRep_norm (a : A) : ‖restrictedRep R π a‖ = ‖π (R.ι a)‖ := rfl

theorem restrictedRep_intertwine (a : A) (x : K) : restrictedRep R π a x = π (R.ι a) x := rfl

end Restrict

end Bost.Criterion.Haar
