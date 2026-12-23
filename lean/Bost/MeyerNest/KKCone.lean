module

public import Bost.MeyerNest.KKCone.Completion

@[expose] public section

noncomputable section

namespace Bost.MeyerNest

open CategoryTheory Limits Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

namespace KKCone

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem cocone_gen {A B : KK.Obj.{u} 𝕜 G} (f : A ⟶ B) :
    ∃ d ∈ gen, Nonempty (Arrow.mk f ≅ Arrow.mk d.w) := by
  obtain ⟨F⟩ := KK.nonempty_skandalisFactorization f
  refine ⟨tri F.η, ⟨_, _, _, rfl⟩, ⟨Arrow.isoMk' _ _
    ⟨F.inv, KK.ofHom F.θ, F.inv_hom, F.hom_inv⟩ (Iso.refl B) ?_⟩⟩
  change F.inv ≫ KK.ofHom F.η = f ≫ 𝟙 B
  rw [← F.fac, ← Category.assoc, F.inv_hom, Category.id_comp, Category.comp_id]

theorem complete_tri {X Y X' Y' : KK.Obj.{u} 𝕜 G} (f : KK.EquivHom X Y) (f' : KK.EquivHom X' Y')
    (α : X ⟶ X') (β : Y ⟶ Y') (h : KK.ofHom f ≫ β = α ≫ KK.ofHom f') :
    ∃ γ : obj f ⟶ obj f', KK.ofHom (incl f) ≫ γ = S.map β ≫ KK.ofHom (incl f') ∧
      KK.ofHom (proj f) ≫ α = γ ≫ KK.ofHom (proj f') :=
  fills_of_lift f f' α β h

def coneClass : Stable.ConeClass (S : KK.Obj.{u} 𝕜 G ⥤ _) :=
  Stable.ConeClass.ofGen gen zero_gen
    (by
      rintro _ ⟨X, Y, f, rfl⟩
      exact ⟨_, ⟨_, _, _, rfl⟩, rot_tri f⟩)
    susp_gen
    cocone_gen
    (by
      rintro _ ⟨X, Y, f, rfl⟩ _ ⟨X', Y', f', rfl⟩ α β h
      exact complete_tri f f' α β h)

theorem coneClass_mem_iff (d : Stable.CTri (S : KK.Obj.{u} 𝕜 G ⥤ _)) :
    coneClass.mem d ↔ ∃ t ∈ gen, Nonempty (Stable.CTri.Iso S d t) := Iff.rfl

end KKCone

end Bost.MeyerNest
