module

public import Bost.Criterion.Haar.GreenEquivIffOf
public import Bost.Criterion.Haar.GreenIdempotentPath
public import Bost.Analytic.IdempotentKZero

@[expose] public noncomputable section

namespace Bost.Criterion.Haar.Green

open Analytic LocallyCompact

universe w

theorem chain_idempotentK [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    {A X Y Z C W : Type w} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra X]
    [NonUnitalCStarAlgebra Y] [NonUnitalCStarAlgebra Z] [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra W] (a : A →⋆ₙₐ[ℂ] X) (c : C →⋆ₙₐ[ℂ] Y) (m : Y →⋆ₙₐ[ℂ] Z)
    (b : X →⋆ₙₐ[ℂ] W) (d : Z →⋆ₙₐ[ℂ] W)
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
    (q : A) (hq : q * q = q) (p : C) (hp : p * p = p) (v : W) (hv : v * v = 0)
    (hsource : star v * v = b (a q)) (hrange : v * star v = d (m (c p))) :
    (e₁.trans (f₁.trans (f₂.symm.trans (e₃.symm.trans e₂.symm))))
        (idealIdempotentKZero (𝕜 := ℂ) q hq) = idealIdempotentKZero (𝕜 := ℂ) p hp := by
  refine (chain_eq_iff a c m b d e₁ h₁ e₂ h₂ e₃ h₃ f₁ g₁ f₂ g₂ _ _).mpr ?_
  have hq' : (b.comp a) q * (b.comp a) q = (b.comp a) q :=
    (map_mul (b.comp a) q q).symm.trans (congrArg (b.comp a) hq)
  have hp' : (d.comp (m.comp c)) p * (d.comp (m.comp c)) p = (d.comp (m.comp c)) p :=
    (map_mul (d.comp (m.comp c)) p p).symm.trans (congrArg (d.comp (m.comp c)) hp)
  have k₁ := map_idealIdempotentKZero_eq (𝕜 := ℂ) (b.comp a).toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom (b.comp a)) q hq _ hq' rfl
  have k₂ := map_idealIdempotentKZero_eq (𝕜 := ℂ) (d.comp (m.comp c)).toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom (d.comp (m.comp c))) p hp _ hp' rfl
  rw [k₁, k₂]
  exact idempotentClass_of_partialIsometry W v _ _ hv hsource hrange _ _

end Bost.Criterion.Haar.Green
