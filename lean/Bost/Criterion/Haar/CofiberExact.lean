module

public import Bost.Criterion.Haar.ConeExact
public import Bost.MeyerNest.KKCone.Cofiber

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

open KKCone

variable {Z : Obj.{u} 𝕜 G} (F : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}) [F.Additive]
    (hF : ConeExact F) {d : X ⟶ Y} (r : SkandalisFactorization d)
    (e : S.obj Z ≅ obj r.η) (g : Y ⟶ Z)
    (hg : S.map g = ofHom (incl r.η) ≫ e.inv)

include hF hg in
theorem cofiber_surjective (hi : Function.Injective (F.map d)) :
    Function.Surjective (F.map (S.map g)) := by
  have : IsIso (ofHom r.θ) := ⟨⟨r.inv,r.hom_inv,r.inv_hom⟩⟩
  have hi' : Function.Injective (F.map (ofHom r.η)) := by
    rw [← r.fac,F.map_comp]
    exact hi.comp ((ConcreteCategory.isIso_iff_bijective _).mp
      (inferInstance : IsIso (F.map (ofHom r.θ)))).1
  erw [hg,F.map_comp]
  exact ((ConcreteCategory.isIso_iff_bijective _).mp
    (inferInstance : IsIso (F.map e.inv))).2.comp (fiber_surjective F hF r.η hi')

include hF hg in
theorem cofiber_exact : Exact (F.map (S.map d)) (F.map (S.map g)) := by
  have : IsIso (ofHom r.θ) := ⟨⟨r.inv,r.hom_inv,r.inv_hom⟩⟩
  have he := ((ConcreteCategory.isIso_iff_bijective _).mp
    (inferInstance : IsIso (F.map e.inv))).1
  have ht := ((ConcreteCategory.isIso_iff_bijective _).mp
    (inferInstance : IsIso (F.map (S.map (ofHom r.θ))))).2
  have hp : F.map (S.map (ofHom r.θ)) ≫ F.map (S.map d) = F.map (ofHom r.η.susp) := by
    erw [← F.map_comp,← S.map_comp,r.fac,suspension_map_ofHom]
    rfl
  intro x
  erw [hg,F.map_comp,ConcreteCategory.comp_apply]
  constructor
  · intro hx
    have hh : F.map (ofHom (incl r.η)) x = 0 := he (hx.trans (map_zero _).symm)
    obtain ⟨a,ha⟩ := (susp_exact F hF r.η x).mp hh
    rw [← hp] at ha
    exact ⟨_,ha⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := ht y
    have hy := (susp_exact F hF r.η _).mpr
      ⟨a,(ConcreteCategory.congr_hom hp a).symm⟩
    exact (congrArg (F.map e.inv) hy).trans (map_zero _)

end Bost.Criterion.Haar
