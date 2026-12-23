module

public import Bost.MeyerNest.KKCone.Projection
public import Bost.KK.Descent.Factorization.Basic
public import Bost.KK.Descent.Factorization.CycleFactor

@[expose] public section

noncomputable section

namespace Bost.KK.Factorization

open CategoryTheory

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem isIso_ofHom_pr {X L Y : Obj.{u} 𝕜 G} (ψ : EquivHom X L) (ι : EquivHom Y L)
    (h : IsIso (ofHom ι)) : IsIso (ofHom (pr ψ ι)) :=
  MeyerNest.KKCone.projection_isIso ψ ι

theorem exists_stableFactorization {X Y : Obj.{u} 𝕜 G} (a : X ⟶ Y) :
    ∃ (X₁ L : Obj.{u} 𝕜 G) (θ : EquivHom X₁ X) (ι : EquivHom Y L) (ψ : EquivHom X₁ L),
      IsIso (ofHom θ) ∧ IsIso (ofHom ι) ∧ ofHom θ ≫ a ≫ ofHom ι = ofHom ψ := by
  obtain ⟨s⟩ := cls_roof a
  have : IsIso (ofHom s.θ) := ⟨s.inv,s.hom_inv,s.inv_hom⟩
  refine ⟨s.src,Y,s.θ,EquivHom.id Y,s.η,inferInstance,?_,?_⟩
  · rw [ofHom_id]; infer_instance
  · rw [ofHom_id,Category.comp_id,s.fac]

theorem nonempty_skandalisFactorization_of_stable {X Y : Obj.{u} 𝕜 G} (a : X ⟶ Y) :
    Nonempty (SkandalisFactorization a) := by
  obtain ⟨X₁, L, θ, ι, ψ, hθ, hι, hfac⟩ := exists_stableFactorization a
  have := hθ
  have := hι
  have := isIso_ofHom_pr ψ ι hι
  have hθ₂ : ofHom ((pr ψ ι).comp θ) = ofHom (pr ψ ι) ≫ ofHom θ := ofHom_comp _ _
  have : IsIso (ofHom ((pr ψ ι).comp θ)) := by
    rw [hθ₂]
    infer_instance
  refine ⟨⟨obj ψ ι, (pr ψ ι).comp θ, ev ψ ι, inv (ofHom ((pr ψ ι).comp θ)),
    IsIso.hom_inv_id _, IsIso.inv_hom_id _, ?_⟩⟩
  rw [← cancel_mono (ofHom ι)]
  calc (ofHom ((pr ψ ι).comp θ) ≫ a) ≫ ofHom ι
        = ofHom (pr ψ ι) ≫ (ofHom θ ≫ a ≫ ofHom ι) := by
          simp only [hθ₂, Category.assoc]
    _ = ofHom ((pr ψ ι).comp ψ) := by rw [hfac, ofHom_comp]
    _ = ofHom ((ev ψ ι).comp ι) := ofHom_pr_comp ψ ι
    _ = ofHom (ev ψ ι) ≫ ofHom ι := ofHom_comp _ _

end Bost.KK.Factorization
