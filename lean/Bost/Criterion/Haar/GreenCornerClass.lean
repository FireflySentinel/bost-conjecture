module

public import Bost.Criterion.Haar.GreenNaturalityK
public import Bost.Criterion.Haar.GreenFullCorner
public import Bost.Criterion.Haar.GreenIdempotentPath
public import Bost.Analytic.IdempotentKZero

@[expose] public noncomputable section

namespace Bost.Criterion.Haar.Green

open Analytic LocallyCompact Function

universe w

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

theorem kmap_comp_bijective {A B E : Type w} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra E] (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] E)
    (hf : Bijective (nonUnitalKComparisonMap f.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom f) 0))
    (hg : Bijective (nonUnitalKComparisonMap g.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom g) 0)) :
    Bijective (nonUnitalKComparisonMap (g.comp f).toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom (g.comp f)) 0) := by
  have h : ⇑(nonUnitalKComparisonMap (g.comp f).toNonUnitalAlgHom
        (continuous_nonUnitalCStarHom (g.comp f)) 0) =
      nonUnitalKComparisonMap g.toNonUnitalAlgHom (continuous_nonUnitalCStarHom g) 0 ∘
        nonUnitalKComparisonMap f.toNonUnitalAlgHom (continuous_nonUnitalCStarHom f) 0 :=
    funext fun x => DFunLike.congr_fun (nonUnitalKComparisonMap_comp (𝕜 := ℂ) 0
      f.toNonUnitalAlgHom g.toNonUnitalAlgHom (continuous_nonUnitalCStarHom f)
      (continuous_nonUnitalCStarHom g) (continuous_nonUnitalCStarHom (g.comp f))) x
  rw [h]
  exact hg.comp hf

theorem kmap_bijective_of_bijective {A B : Type w} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (f : A →⋆ₙₐ[ℂ] B) (hf : Bijective f) :
    Bijective (nonUnitalKComparisonMap f.toNonUnitalAlgHom (continuous_nonUnitalCStarHom f) 0) := by
  have h : ⇑(nonUnitalKComparisonMap f.toNonUnitalAlgHom (continuous_nonUnitalCStarHom f) 0) =
      starHomKEquiv f hf :=
    funext fun x => (starHomKEquiv_apply f hf x).symm
  rw [h]
  exact (starHomKEquiv f hf).bijective

section Corner

variable {A C W : Type w} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra C]
  [NonUnitalCStarAlgebra W] (i : A →⋆ₙₐ[ℂ] W) (j : C →⋆ₙₐ[ℂ] W)
  (hi : Bijective (nonUnitalKComparisonMap i.toNonUnitalAlgHom (continuous_nonUnitalCStarHom i) 0))
  (hj : Bijective (nonUnitalKComparisonMap j.toNonUnitalAlgHom (continuous_nonUnitalCStarHom j) 0))

def cornerK : NonUnitalK ℂ (I := A) 0 ≃+ NonUnitalK ℂ (I := C) 0 :=
  (AddEquiv.ofBijective (nonUnitalKComparisonMap i.toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom i) 0) hi).trans
    (AddEquiv.ofBijective (nonUnitalKComparisonMap j.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom j) 0) hj).symm

theorem cornerK_eq_iff (x : NonUnitalK ℂ (I := A) 0) (y : NonUnitalK ℂ (I := C) 0) :
    cornerK i j hi hj x = y ↔
      nonUnitalKComparisonMap i.toNonUnitalAlgHom (continuous_nonUnitalCStarHom i) 0 x =
        nonUnitalKComparisonMap j.toNonUnitalAlgHom (continuous_nonUnitalCStarHom j) 0 y := by
  change (AddEquiv.ofBijective (nonUnitalKComparisonMap j.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom j) 0) hj).symm
    (AddEquiv.ofBijective (nonUnitalKComparisonMap i.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom i) 0) hi x) = y ↔ _
  rw [AddEquiv.symm_apply_eq]
  rfl

theorem cornerK_idempotent [NeZero (BottData.c ℂ)] (q : A) (hq : q * q = q) (p : C)
    (hp : p * p = p) (v : W) (hv : v * v = 0) (hsource : star v * v = i q)
    (hrange : v * star v = j p) :
    cornerK i j hi hj (idealIdempotentKZero (𝕜 := ℂ) q hq) =
      idealIdempotentKZero (𝕜 := ℂ) p hp := by
  refine (cornerK_eq_iff i j hi hj _ _).mpr ?_
  have hq' : i q * i q = i q := (map_mul i q q).symm.trans (congrArg i hq)
  have hp' : j p * j p = j p := (map_mul j p p).symm.trans (congrArg j hp)
  have k₁ := map_idealIdempotentKZero_eq (𝕜 := ℂ) i.toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom i) q hq _ hq' rfl
  have k₂ := map_idealIdempotentKZero_eq (𝕜 := ℂ) j.toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom j) p hp _ hp' rfl
  rw [k₁, k₂]
  exact idempotentClass_of_partialIsometry W v _ _ hv hsource hrange _ _

end Corner

theorem cornerK_natural {A A' C C' W W' : Type w} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra C']
    [NonUnitalCStarAlgebra W] [NonUnitalCStarAlgebra W']
    (i : A →⋆ₙₐ[ℂ] W) (j : C →⋆ₙₐ[ℂ] W) (i' : A' →⋆ₙₐ[ℂ] W') (j' : C' →⋆ₙₐ[ℂ] W')
    (hi : Bijective (nonUnitalKComparisonMap i.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom i) 0))
    (hj : Bijective (nonUnitalKComparisonMap j.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom j) 0))
    (hi' : Bijective (nonUnitalKComparisonMap i'.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom i') 0))
    (hj' : Bijective (nonUnitalKComparisonMap j'.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom j') 0))
    (q : A →⋆ₙₐ[ℂ] A') (r : C →⋆ₙₐ[ℂ] C') (ψ : W →⋆ₙₐ[ℂ] W')
    (hA : ψ.comp i = i'.comp q) (hC : ψ.comp j = j'.comp r) (x : NonUnitalK ℂ (I := A) 0) :
    cornerK i' j' hi' hj'
        (nonUnitalKComparisonMap q.toNonUnitalAlgHom (continuous_nonUnitalCStarHom q) 0 x) =
      nonUnitalKComparisonMap r.toNonUnitalAlgHom (continuous_nonUnitalCStarHom r) 0
        (cornerK i j hi hj x) :=
  kequiv_natural_of_iff i j i' j' q r ψ (cornerK i j hi hj) (cornerK i' j' hi' hj')
    (cornerK_eq_iff i j hi hj) (cornerK_eq_iff i' j' hi' hj') hA hC x

end Bost.Criterion.Haar.Green
