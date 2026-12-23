module

public import Bost.MeyerNest.KKCone.ChangeSource
public import Bost.KK.Descent.Factorization

@[expose] public section

noncomputable section
open CategoryTheory unitInterval

namespace Bost.MeyerNest.KKCone

open KK Loop

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z W : Obj.{u} 𝕜 G}
  {X' Y' : Obj.{u} 𝕜 G}
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]


theorem Fills.trans {f : EquivHom X Y} {g : EquivHom Z W} {k : EquivHom X' Y'}
    {α : X ⟶ Z} {β : Y ⟶ W} {α' : Z ⟶ X'} {β' : W ⟶ Y'}
    (h : Fills f g α β) (h' : Fills g k α' β') : Fills f k (α ≫ α') (β ≫ β') := by
  obtain ⟨c,hc,hd⟩ := h
  obtain ⟨c',hc',hd'⟩ := h'
  refine ⟨c ≫ c', ?_, ?_⟩
  · erw [← Category.assoc, hc, Category.assoc, hc', S.map_comp]
    exact (Category.assoc _ _ _).symm
  rw [← Category.assoc, hd, Category.assoc, hd', Category.assoc]

variable (f : EquivHom X Y) (g : EquivHom Z W) (b : EquivHom Y W)

def comparisonSquare (e : EquivHom X' (pb (f.comp b) g)) :
    Square ((e.comp (fst (f.comp b) g)).comp f) g (EquivHom.id _)
      ((proj ((e.comp (fst (f.comp b) g)).comp f)).comp (e.comp (snd (f.comp b) g))) b where
  H t := (proj _).comp (e.comp (along (f.comp b) g t))
  cont _ := along_continuous (f.comp b) g _
  start _ := along_zero (f.comp b) g _
  stop _ := along_one (f.comp b) g _

theorem fills_comparison (e : EquivHom X' (pb (f.comp b) g)) :
    Fills ((e.comp (fst (f.comp b) g)).comp f) g (ofHom (e.comp (snd (f.comp b) g))) (ofHom b) := by
  let k := (e.comp (fst (f.comp b) g)).comp f
  let H := comparisonSquare f g b e
  refine ⟨ofHom H.map, ?_, ?_⟩
  · apply H.compatible (incl k) (fun _ => rfl)
    · intro y
      exact map_zero (e.comp (snd (f.comp b) g)).toHom
    · intro y t
      exact map_zero (e.comp (along (f.comp b) g t)).toHom
  rw [← ofHom_comp, ← ofHom_comp, H.proj_map]


theorem fills_hom_right (α : X ⟶ Z)
    (h : ofHom f ≫ ofHom b = α ≫ ofHom g) : Fills f g α (ofHom b) := by
  obtain ⟨s, hs, ht⟩ := lift_morphism (f.comp b) g α ((ofHom_comp f b).trans h)
  obtain ⟨F⟩ := nonempty_skandalisFactorization s
  let p := F.η.comp (fst (f.comp b) g)
  have hp : ofHom p = ofHom F.θ := by
    rw [show ofHom p = _ from ofHom_comp F.η _, ← F.fac, Category.assoc, hs, Category.comp_id]
  have hp' : IsIso (ofHom p) := by
    rw [hp]
    exact ⟨F.inv, F.hom_inv, F.inv_hom⟩
  have := Factorization.isIso_ofHom_pr (proj f) p hp'
  have e := (fills_source f p).trans (fills_comparison f g b F.η)
  have he : inv (ofHom p) ≫ ofHom (F.η.comp (snd (f.comp b) g)) = α := by
    rw [ofHom_comp F.η (snd _ _), ← F.fac, Category.assoc, ht, ← hp, IsIso.inv_hom_id_assoc]
  rw [Category.id_comp, he] at e
  exact e

theorem fills_of_lift (α : X ⟶ Z) (β : Y ⟶ W)
    (h : ofHom f ≫ β = α ≫ ofHom g) : Fills f g α β := by
  obtain ⟨F⟩ := nonempty_skandalisFactorization β
  have hθ : IsIso (ofHom F.θ) := ⟨F.inv, F.hom_inv, F.inv_hom⟩
  have := Factorization.isIso_ofHom_pr f F.θ hθ
  have eh : ofHom (snd f F.θ) ≫ ofHom F.η = (ofHom (fst f F.θ) ≫ α) ≫ ofHom g := by
    rw [← F.fac, ← Category.assoc, ← ofHom_fst_comp, Category.assoc, h, Category.assoc]
  have e := (fills_target f F.θ).trans
    (fills_hom_right (snd f F.θ) g F.η _ eh)
  rw [IsIso.inv_hom_id_assoc, ← F.fac, IsIso.inv_hom_id_assoc] at e
  exact e

end Bost.MeyerNest.KKCone
