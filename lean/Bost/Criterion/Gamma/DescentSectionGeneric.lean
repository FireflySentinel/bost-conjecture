module

public import Bost.Criterion.Gamma.PartialIsometry
public import Bost.LocallyCompact.HaarRegularCoefficientMap
public import Bost.Analytic.NonUnitalKFunctoriality
public import Mathlib.Algebra.Category.Grp.Basic

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.Criterion.Gamma

open Analytic LocallyCompact

universe w

theorem map_eq_of_corner {C : Type*} [Category C] (F : C ⥤ AddCommGrpCat.{w}) {A X D K : C}
    {inv : A ⟶ D} {a : A ⟶ X} {d : X ⟶ D} {m : D ⟶ K} {r : K ⟶ D} {q : X ⟶ K} {p : F.obj A}
    {x : F.obj X} {z : F.obj D} (hsplit : inv = a ≫ d) (hm : m ≫ r = 𝟙 D) (hd : d ≫ m = q)
    (hpt : F.map a p = x) (hx : F.map q x = F.map m z) : F.map inv p = z := by
  have hinj : Function.Injective (F.map m) := by
    refine Function.LeftInverse.injective (g := F.map r) fun y => ?_
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, hm, F.map_id]
    rfl
  refine hinj ?_
  rw [hsplit, F.map_comp, ConcreteCategory.comp_apply, hpt, ← ConcreteCategory.comp_apply,
    ← F.map_comp, hd, hx]

theorem kComparison_comp_of_cornerIsometry {R S A : Type*} {iR : NonUnitalCStarAlgebra R}
    {iS : NonUnitalCStarAlgebra S} {iA : NonUnitalCStarAlgebra A} [BottData ℂ] [NeZero (BottData.d ℂ)]
    {f : R →⋆ₙₐ[ℂ] A} {p : R →⋆ₙₐ[ℂ] S} {q : S →⋆ₙₐ[ℂ] A} {w : R →ₗ[ℂ] A}
    (h : CornerIsometry f (q.comp p) w) (j : ℤ) (z : NonUnitalK ℂ (I := R) j) :
    nonUnitalKComparisonMap q.toNonUnitalAlgHom (continuous_nonUnitalCStarHom q) j
        (nonUnitalKComparisonMap p.toNonUnitalAlgHom (continuous_nonUnitalCStarHom p) j z) =
      nonUnitalKComparisonMap f.toNonUnitalAlgHom (continuous_nonUnitalCStarHom f) j z := by
  have h₁ := nonUnitalKComparisonMap_comp j p.toNonUnitalAlgHom q.toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom p) (continuous_nonUnitalCStarHom q)
    (continuous_nonUnitalCStarHom (q.comp p))
  have h₂ := h.comparisonMap_eq (continuous_nonUnitalCStarHom f)
    (continuous_nonUnitalCStarHom (q.comp p)) j
  exact (DFunLike.congr_fun h₁.symm z).trans (DFunLike.congr_fun h₂.symm z)

end Bost.Criterion.Gamma
