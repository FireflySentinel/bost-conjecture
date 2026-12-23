module

public import Bost.Analytic.NonUnitalKFunctoriality
public import Bost.LocallyCompact.HaarRegularCoefficientMap

@[expose] public noncomputable section

namespace Bost.Criterion.Haar.Green

open Analytic LocallyCompact

universe w

theorem kequiv_natural_of_iff [BottData ℂ] [NeZero (BottData.d ℂ)] {A A' C C' W W' : Type w}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra C'] [NonUnitalCStarAlgebra W] [NonUnitalCStarAlgebra W']
    (a : A →⋆ₙₐ[ℂ] W) (c : C →⋆ₙₐ[ℂ] W) (a' : A' →⋆ₙₐ[ℂ] W') (c' : C' →⋆ₙₐ[ℂ] W')
    (q : A →⋆ₙₐ[ℂ] A') (r : C →⋆ₙₐ[ℂ] C') (ψ : W →⋆ₙₐ[ℂ] W')
    (k : NonUnitalK ℂ (I := A) 0 ≃+ NonUnitalK ℂ (I := C) 0)
    (k' : NonUnitalK ℂ (I := A') 0 ≃+ NonUnitalK ℂ (I := C') 0)
    (hk : ∀ x y, k x = y ↔
      nonUnitalKComparisonMap a.toNonUnitalAlgHom (continuous_nonUnitalCStarHom a) 0 x =
        nonUnitalKComparisonMap c.toNonUnitalAlgHom (continuous_nonUnitalCStarHom c) 0 y)
    (hk' : ∀ x y, k' x = y ↔
      nonUnitalKComparisonMap a'.toNonUnitalAlgHom (continuous_nonUnitalCStarHom a') 0 x =
        nonUnitalKComparisonMap c'.toNonUnitalAlgHom (continuous_nonUnitalCStarHom c') 0 y)
    (hA : ψ.comp a = a'.comp q) (hC : ψ.comp c = c'.comp r) (x : NonUnitalK ℂ (I := A) 0) :
    k' (nonUnitalKComparisonMap q.toNonUnitalAlgHom (continuous_nonUnitalCStarHom q) 0 x) =
      nonUnitalKComparisonMap r.toNonUnitalAlgHom (continuous_nonUnitalCStarHom r) 0 (k x) := by
  have kA := DFunLike.congr_fun (nonUnitalKComparisonMap_natural (𝕜 := ℂ) 0
    a.toNonUnitalAlgHom a'.toNonUnitalAlgHom q.toNonUnitalAlgHom ψ.toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom a) (continuous_nonUnitalCStarHom a')
    (continuous_nonUnitalCStarHom q) (continuous_nonUnitalCStarHom ψ)
    (congrArg NonUnitalStarAlgHom.toNonUnitalAlgHom hA)) x
  have kC := DFunLike.congr_fun (nonUnitalKComparisonMap_natural (𝕜 := ℂ) 0
    c.toNonUnitalAlgHom c'.toNonUnitalAlgHom r.toNonUnitalAlgHom ψ.toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom c) (continuous_nonUnitalCStarHom c')
    (continuous_nonUnitalCStarHom r) (continuous_nonUnitalCStarHom ψ)
    (congrArg NonUnitalStarAlgHom.toNonUnitalAlgHom hC)) (k x)
  exact (hk' _ _).mpr (kA.symm.trans ((congrArg
    (nonUnitalKComparisonMap ψ.toNonUnitalAlgHom (continuous_nonUnitalCStarHom ψ) 0)
    ((hk x _).mp rfl)).trans kC))

end Bost.Criterion.Haar.Green
