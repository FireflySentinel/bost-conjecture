module

public import Mathlib
public import Mathlib.Analysis.Normed.Module.TransferInstance

@[expose] public section

noncomputable section
open TopologicalSpace

namespace Bost.KK.External

universe u

section Transport

variable {X : Type*} [NonUnitalCStarAlgebra X] [Small.{u} X]

def SmallCStar (X : Type*) [NonUnitalCStarAlgebra X] [Small.{u} X] := Shrink.{u} X

abbrev shrinkEquiv : SmallCStar.{u} X ≃ X := (equivShrink X).symm

instance : NonUnitalRing (SmallCStar.{u} X) := (shrinkEquiv (X := X)).nonUnitalRing

abbrev shrinkRingEquiv : SmallCStar.{u} X ≃+* X := (shrinkEquiv (X := X)).ringEquiv

instance : NonUnitalNormedRing (SmallCStar.{u} X) :=
  NonUnitalNormedRing.induced _ _ (shrinkRingEquiv (X := X)) (shrinkEquiv (X := X)).injective

instance : NormedSpace ℂ (SmallCStar.{u} X) := (shrinkRingEquiv (X := X)).toAddEquiv.normedSpace ℂ

instance : Star (SmallCStar.{u} X) := ⟨fun x => (shrinkEquiv (X := X)).symm (star (shrinkEquiv x))⟩

@[simp] theorem shrink_map_mul (x y : SmallCStar.{u} X) :
    shrinkEquiv (x * y) = shrinkEquiv x * shrinkEquiv y := map_mul (shrinkRingEquiv (X := X)) x y

@[simp] theorem shrink_map_add (x y : SmallCStar.{u} X) :
    shrinkEquiv (x + y) = shrinkEquiv x + shrinkEquiv y := map_add (shrinkRingEquiv (X := X)) x y

theorem shrink_star_apply (x : SmallCStar.{u} X) :
    shrinkEquiv (star x) = star (shrinkEquiv x) := Equiv.apply_symm_apply _ _

instance : StarRing (SmallCStar.{u} X) where
  star_involutive x := (shrinkEquiv (X := X)).injective (by simp only [shrink_star_apply, star_star])
  star_mul x y := (shrinkEquiv (X := X)).injective (by simp only [shrink_star_apply, shrink_map_mul, star_mul])
  star_add x y := (shrinkEquiv (X := X)).injective (by simp only [shrink_star_apply, shrink_map_add, star_add])

@[simp] theorem shrink_map_star (x : SmallCStar.{u} X) :
    shrinkEquiv (star x) = star (shrinkEquiv x) := Equiv.apply_symm_apply _ _

@[simp] theorem shrink_map_smul (r : ℂ) (x : SmallCStar.{u} X) :
    shrinkEquiv (r • x) = r • shrinkEquiv x := Equiv.apply_symm_apply _ _

instance : IsScalarTower ℂ (SmallCStar.{u} X) (SmallCStar.{u} X) where
  smul_assoc r x y := (shrinkEquiv (X := X)).injective (by
    change shrinkEquiv ((r • x) * y) = shrinkEquiv (r • (x * y))
    simp only [shrink_map_mul, shrink_map_smul, smul_mul_assoc])

instance : SMulCommClass ℂ (SmallCStar.{u} X) (SmallCStar.{u} X) where
  smul_comm r x y := (shrinkEquiv (X := X)).injective (by
    change shrinkEquiv (r • (x * y)) = shrinkEquiv (x * (r • y))
    simp only [shrink_map_mul, shrink_map_smul, mul_smul_comm])

instance : StarModule ℂ (SmallCStar.{u} X) where
  star_smul r x := (shrinkEquiv (X := X)).injective (by
    simp only [shrink_map_star, shrink_map_smul, star_smul])

def shrinkIsometry : SmallCStar.{u} X ≃ᵢ X where
  toEquiv := shrinkEquiv
  isometry_toFun := AddMonoidHomClass.isometry_of_norm (shrinkRingEquiv (X := X)) (fun _ => rfl)

instance : CompleteSpace (SmallCStar.{u} X) := (shrinkIsometry (X := X)).completeSpace_iff.mpr inferInstance

instance : CStarRing (SmallCStar.{u} X) where
  norm_mul_self_le x := by
    change ‖shrinkRingEquiv x‖ * ‖shrinkRingEquiv x‖ ≤ ‖shrinkRingEquiv (star x * x)‖
    rw [map_mul]
    exact (CStarRing.norm_mul_self_le (shrinkEquiv x)).trans_eq (by
      change ‖star (shrinkEquiv x) * shrinkEquiv x‖ = ‖shrinkEquiv (star x) * shrinkEquiv x‖
      rw [shrink_map_star])

instance : NonUnitalCStarAlgebra (SmallCStar.{u} X) where

instance [SeparableSpace X] : SeparableSpace (SmallCStar.{u} X) :=
  (shrinkIsometry (X := X)).symm.surjective.denseRange.separableSpace
    (shrinkIsometry (X := X)).symm.continuous

def shrinkDown : SmallCStar.{u} X →⋆ₙₐ[ℂ] X where
  toFun := shrinkEquiv
  map_zero' := map_zero (shrinkRingEquiv (X := X))
  map_add' := shrink_map_add
  map_mul' := shrink_map_mul
  map_star' := shrink_map_star
  map_smul' := shrink_map_smul

def shrinkUp : X →⋆ₙₐ[ℂ] SmallCStar.{u} X where
  toFun := shrinkEquiv.symm
  map_zero' := (shrinkEquiv (X := X)).injective (by
    rw [Equiv.apply_symm_apply]
    exact (map_zero (shrinkRingEquiv (X := X))).symm)
  map_add' x y := (shrinkEquiv (X := X)).injective (by
    rw [shrink_map_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  map_mul' x y := (shrinkEquiv (X := X)).injective (by
    rw [shrink_map_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  map_star' x := (shrinkEquiv (X := X)).injective (by
    rw [shrink_map_star, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  map_smul' r x := (shrinkEquiv (X := X)).injective (by
    rw [shrink_map_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl)

end Transport

end Bost.KK.External
