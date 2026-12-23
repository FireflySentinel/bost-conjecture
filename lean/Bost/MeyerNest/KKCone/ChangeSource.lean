module

public import Bost.MeyerNest.KKCone.ChangeTarget

@[expose] public section

noncomputable section
open CategoryTheory unitInterval

namespace Bost.MeyerNest.KKCone

open KK Loop

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z W : Obj.{u} 𝕜 G} (f : EquivHom X Y) (a : EquivHom Z X)


def liftIncl : EquivHom Y.susp (pb (proj f) a) :=
  intoPb (proj f) a (incl f) (EquivHom.zero _ _) (fun _ => EquivHom.zero _ _)
    (fun _ => continuous_const) (fun _ => rfl) (fun _ => (map_zero a.toHom).symm)

def sourceSquare :
    Square f (a.comp f) (fst (proj f) a) (snd (proj f) a) (EquivHom.id Y) where
  H t := (along (proj f) a t).comp f
  cont p := (Factorization.continuous_equivHom f).comp (along_continuous (proj f) a p)
  start p := congrArg f.toHom (along_zero (proj f) a p)
  stop p := congrArg f.toHom (along_one (proj f) a p)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem ofHom_fst_comp (a : EquivHom Z Y) : ofHom (fst f a) ≫ ofHom f =
    ofHom (snd f a) ≫ ofHom a := by
  rw [← ofHom_comp, ← ofHom_comp]
  exact Factorization.ofHom_pr_comp _ _

theorem fills_source [IsIso (ofHom a)] [IsIso (ofHom (fst (proj f) a))] :
    Fills f (a.comp f) (inv (ofHom a)) (𝟙 Y) := by
  let F := sourceSquare f a
  refine ⟨inv (ofHom (fst (proj f) a)) ≫ ofHom F.map, ?_, ?_⟩
  · have hd : (liftIncl f a).comp (fst (proj f) a) = incl f :=
      EquivHom.ext fun _ => rfl
    have he := F.compatible (liftIncl f a) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => map_zero f.toHom)
    rw [ofHom_id] at he
    rw [← hd, ofHom_comp, Category.assoc, IsIso.hom_inv_id_assoc]
    exact he
  · apply (cancel_epi (ofHom (fst (proj f) a))).mp
    rw [← Category.assoc, ofHom_fst_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      Category.assoc (inv _), IsIso.hom_inv_id_assoc, ← ofHom_comp, F.proj_map]

end Bost.MeyerNest.KKCone
