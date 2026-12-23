module

public import Bost.MeyerNest.KKCone.ChangeSource
public import Bost.MeyerNest.KKCone.Lift

@[expose] public section

noncomputable section
open CategoryTheory unitInterval

namespace Bost.MeyerNest.KKCone

open KK Loop

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z W : Obj.{u} 𝕜 G} (f : EquivHom X Y)


def forgetZero (W : Obj.{u} 𝕜 G) : EquivHom (pb (EquivHom.zero W Y) f) (obj f) :=
  intoCone f (snd _ _) (along _ _) (along_continuous _ _) (along_zero _ _) (along_one _ _)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem cone_exact (α : W ⟶ X)
    (h : α ≫ ofHom f = 0) : ∃ γ : W ⟶ obj f, γ ≫ ofHom (proj f) = α := by
  obtain ⟨s, -, hs⟩ := lift_morphism (EquivHom.zero W Y) f α ((ofHom_zero _ _).trans h.symm)
  refine ⟨s ≫ ofHom (forgetZero f W), ?_⟩
  rw [Category.assoc, ← ofHom_comp]
  exact hs

theorem proj_comp : ofHom (proj f) ≫ ofHom f = 0 := by
  rw [← ofHom_comp, ← ofHom_zero (obj f) Y]
  exact (Loop.homotopic (eval f) (eval_continuous f) (p := EquivHom.zero _ _)
    (q := (proj f).comp f) (eval_zero f) (eval_one f)).symm

theorem incl_proj : ofHom (incl f) ≫ ofHom (proj f) = 0 := by
  rw [← ofHom_comp, ← ofHom_zero Y.susp X]
  exact congrArg ofHom (EquivHom.ext fun _ => rfl)

theorem retract_proj : ofHom (retract f) ≫ ofHom (incl f) = ofHom (proj (proj f)) := by
  have he : ofHom (incl f) = ofHom (embed f) ≫ ofHom (proj (proj f)) := by
    rw [← ofHom_comp]
    exact congrArg ofHom (EquivHom.ext fun _ => rfl)
  rw [he, ← Category.assoc, retract_embed, Category.id_comp]

theorem susp_incl : ofHom f.susp ≫ ofHom (incl f) = 0 := by
  have he := incl_proj (proj f)
  rw [← retract_proj, ← Category.assoc, incl_retract, Preadditive.neg_comp, neg_eq_zero] at he
  exact he

theorem proj_proj_zero [IsIso (ofHom f)] : ofHom (proj (proj f)) = 0 := by
  have hs : IsIso (ofHom f.susp) := by
    rw [← suspension_map_ofHom]
    exact Functor.map_isIso _ _
  have hi : ofHom (incl f) = 0 := by
    rw [← cancel_epi (ofHom f.susp), susp_incl, Limits.comp_zero]
  rw [← retract_proj, hi, Limits.comp_zero]

theorem cone_id_zero [IsIso (ofHom f)] : 𝟙 (obj f) = 0 := by
  have hp : 𝟙 (obj f) ≫ ofHom (proj f) = 0 := by
    rw [Category.id_comp, ← cancel_mono (ofHom f), proj_comp, Limits.zero_comp]
  obtain ⟨γ, hγ⟩ := cone_exact (proj f) _ hp
  rw [← hγ, proj_proj_zero, Limits.comp_zero]

end Bost.MeyerNest.KKCone
