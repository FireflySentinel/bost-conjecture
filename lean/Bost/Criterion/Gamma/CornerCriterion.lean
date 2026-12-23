module

public import Bost.Criterion.Gamma.PartialIsometry
public import Bost.LocallyCompact.HaarReducedRegularComparison
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.Criterion.Gamma

open Analytic KTheory

theorem exists_cornerIsometry_of_representation {R A H E : Type*} [NonUnitalCStarAlgebra R]
    [NonUnitalCStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (f g : R →⋆ₙₐ[ℂ] A) (π : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (hπ : Function.Injective π)
    (lam : R →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (α β : H →L[ℂ] E)
    (hα : ∀ z, adjoint α (α z) = z) (hβ : ∀ z, adjoint β (β z) = z)
    (hβα : ∀ z, adjoint β (α z) = 0)
    (hf : ∀ r, π (f r) = α ∘L lam r ∘L adjoint α)
    (hg : ∀ r, π (g r) = β ∘L lam r ∘L adjoint β)
    (hr : ∀ r, ∃ x, π x = β ∘L lam r ∘L adjoint α) :
    ∃ w : R →ₗ[ℂ] A, CornerIsometry f g w := by
  choose w hw using hr
  have hαβ : ∀ z, adjoint α (β z) = 0 := fun z => by
    refine ext_inner_left ℂ fun y => ?_
    rw [adjoint_inner_right, inner_zero_right, ← adjoint_inner_left, hβα, inner_zero_left]
  have hstar (X Y : H →L[ℂ] E) (L : H →L[ℂ] H) :
      star (X ∘L L ∘L adjoint Y) = Y ∘L star L ∘L adjoint X := by
    simp only [star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]
  have hone (X Y Z W : H →L[ℂ] E) (L M : H →L[ℂ] H) (h : ∀ z, adjoint Y (Z z) = z) :
      (X ∘L L ∘L adjoint Y) * (Z ∘L M ∘L adjoint W) = X ∘L (L * M) ∘L adjoint W :=
    ContinuousLinearMap.ext fun z => congrArg (fun v => X (L v)) (h _)
  have hzero (X Y Z W : H →L[ℂ] E) (L M : H →L[ℂ] H) (h : ∀ z, adjoint Y (Z z) = 0) :
      (X ∘L L ∘L adjoint Y) * (Z ∘L M ∘L adjoint W) = 0 :=
    ContinuousLinearMap.ext fun z => by
      change X (L (adjoint Y (Z (M (adjoint W z))))) = 0
      rw [h, map_zero, map_zero]
  have hadd (a b : R) : w (a + b) = w a + w b := hπ <| by
    rw [map_add π, hw, hw, hw, map_add lam, add_comp, comp_add]
  have hsmul (c : ℂ) (a : R) : w (c • a) = c • w a := hπ <| by
    rw [map_smul π, hw, hw, map_smul lam, smul_comp, comp_smul]
  refine ⟨{ toFun := w, map_add' := hadd, map_smul' := hsmul }, ?_⟩
  exact
    { star_mul := fun a b => hπ <| by
        change π (star (w a) * w b) = π (f (star a * b))
        rw [map_mul π, map_star π, hw, hw, hf, hstar, hone _ _ _ _ _ _ hβ, map_mul lam,
          map_star lam]
      mul_star := fun a b => hπ <| by
        change π (w a * star (w b)) = π (g (a * star b))
        rw [map_mul π, map_star π, hw, hw, hg, hstar, hone _ _ _ _ _ _ hα, map_mul lam,
          map_star lam]
      target_mul := fun a b => hπ <| by
        change π (g a * w b) = π (w (a * b))
        rw [map_mul π, hg, hw, hw, hone _ _ _ _ _ _ hβ, map_mul lam]
      mul_source := fun a b => hπ <| by
        change π (w a * f b) = π (w (a * b))
        rw [map_mul π, hf, hw, hw, hone _ _ _ _ _ _ hα, map_mul lam]
      source_mul := fun a b => hπ <| by
        change π (f a * w b) = π 0
        rw [map_mul π, map_zero π, hf, hw, hzero _ _ _ _ _ _ hαβ]
      mul_target := fun a b => hπ <| by
        change π (w a * g b) = π 0
        rw [map_mul π, map_zero π, hg, hw, hzero _ _ _ _ _ _ hαβ]
      source_target := fun a b => hπ <| by
        rw [map_mul π, map_zero π, hf, hg, hzero _ _ _ _ _ _ hαβ]
      square := fun a b => hπ <| by
        change π (w a * w b) = π 0
        rw [map_mul π, map_zero π, hw, hw, hzero _ _ _ _ _ _ hαβ] }

end Bost.Criterion.Gamma
