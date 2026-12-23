module

public import Bost.Analytic.NonUnitalKFunctoriality
public import Bost.LocallyCompact.HaarRegularCoefficientMap

@[expose] public noncomputable section

namespace Bost.Criterion.Haar.Green

open Analytic LocallyCompact

universe w

theorem chain_eq_iff [BottData ℂ] [NeZero (BottData.d ℂ)] {A X Y Z C W : Type w}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra Y]
    [NonUnitalCStarAlgebra Z] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra W]
    (a : A →⋆ₙₐ[ℂ] X) (c : C →⋆ₙₐ[ℂ] Y) (m : Y →⋆ₙₐ[ℂ] Z) (b : X →⋆ₙₐ[ℂ] W)
    (d : Z →⋆ₙₐ[ℂ] W)
    (e₁ : NonUnitalK ℂ (I := A) 0 ≃+ NonUnitalK ℂ (I := X) 0)
    (h₁ : ∀ x, e₁ x = nonUnitalKComparisonMap a.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom a) 0 x)
    (e₂ : NonUnitalK ℂ (I := C) 0 ≃+ NonUnitalK ℂ (I := Y) 0)
    (h₂ : ∀ x, e₂ x = nonUnitalKComparisonMap c.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom c) 0 x)
    (e₃ : NonUnitalK ℂ (I := Y) 0 ≃+ NonUnitalK ℂ (I := Z) 0)
    (h₃ : ∀ x, e₃ x = nonUnitalKComparisonMap m.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom m) 0 x)
    (f₁ : NonUnitalK ℂ (I := X) 0 ≃+ NonUnitalK ℂ (I := W) 0)
    (g₁ : ∀ x, f₁ x = nonUnitalKComparisonMap b.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom b) 0 x)
    (f₂ : NonUnitalK ℂ (I := Z) 0 ≃+ NonUnitalK ℂ (I := W) 0)
    (g₂ : ∀ x, f₂ x = nonUnitalKComparisonMap d.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom d) 0 x)
    (x : NonUnitalK ℂ (I := A) 0) (y : NonUnitalK ℂ (I := C) 0) :
    (e₁.trans (f₁.trans (f₂.symm.trans (e₃.symm.trans e₂.symm)))) x = y ↔
      nonUnitalKComparisonMap (b.comp a).toNonUnitalAlgHom
          (continuous_nonUnitalCStarHom (b.comp a)) 0 x =
        nonUnitalKComparisonMap (d.comp (m.comp c)).toNonUnitalAlgHom
          (continuous_nonUnitalCStarHom (d.comp (m.comp c))) 0 y := by
  have hl : nonUnitalKComparisonMap (b.comp a).toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom (b.comp a)) 0 x = f₁ (e₁ x) := by
    rw [g₁, h₁]
    exact DFunLike.congr_fun (nonUnitalKComparisonMap_comp (𝕜 := ℂ) 0 a.toNonUnitalAlgHom
      b.toNonUnitalAlgHom (continuous_nonUnitalCStarHom a) (continuous_nonUnitalCStarHom b)
      (continuous_nonUnitalCStarHom (b.comp a))) x
  have hr : nonUnitalKComparisonMap (d.comp (m.comp c)).toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom (d.comp (m.comp c))) 0 y = f₂ (e₃ (e₂ y)) := by
    rw [g₂, h₃, h₂]
    have k₁ := DFunLike.congr_fun (nonUnitalKComparisonMap_comp (𝕜 := ℂ) 0 c.toNonUnitalAlgHom
      m.toNonUnitalAlgHom (continuous_nonUnitalCStarHom c) (continuous_nonUnitalCStarHom m)
      (continuous_nonUnitalCStarHom (m.comp c))) y
    have k₂ := DFunLike.congr_fun (nonUnitalKComparisonMap_comp (𝕜 := ℂ) 0
      (m.comp c).toNonUnitalAlgHom d.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom (m.comp c)) (continuous_nonUnitalCStarHom d)
      (continuous_nonUnitalCStarHom (d.comp (m.comp c)))) y
    exact k₂.trans (congrArg (nonUnitalKComparisonMap d.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom d) 0) k₁)
  rw [hl, hr]
  change e₂.symm (e₃.symm (f₂.symm (f₁ (e₁ x)))) = y ↔ _
  rw [AddEquiv.symm_apply_eq, AddEquiv.symm_apply_eq, AddEquiv.symm_apply_eq]

end Bost.Criterion.Haar.Green
