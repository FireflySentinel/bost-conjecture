module

public import Bost.MeyerNest.KKCone.Pullback
public import Bost.KK.Gluing.Paste

@[expose] public noncomputable section
open CategoryTheory unitInterval

namespace Bost.MeyerNest.KKCone

open KK KK.Gluing Loop

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z W : Obj.{u} 𝕜 G} (f : EquivHom X Y) (b : EquivHom Z Y)

abbrev cylinder := pb f (EquivHom.id Y)

def firstLink : Diagram (cylinder f) X Y.path Y where
  l := fst f (EquivHom.id Y)
  r := ⟨Factorization.path f (EquivHom.id Y),fun _ _ => rfl⟩
  f := f
  g := Y.ev 0
  comm p := p.property.1.symm
  norm_eq p := by
    change ‖p.val‖ = max ‖p.val.1‖ ‖p.val.2.1‖
    rw [Prod.norm_def, Prod.norm_def, max_eq_left (show ‖p.val.2.2‖ ≤ ‖p.val.2.1‖ from
      (congrArg norm (show p.val.2.2 = p.val.2.1 1 from p.property.2.symm)).le.trans
        (p.val.2.1.norm_coe_le_norm 1))]
  onto a h he := ⟨⟨(a,h,h 1),he.symm,rfl⟩,rfl,rfl⟩

def retractPath : EquivHom (pb f b) (cylinder f) :=
  intoPb f (EquivHom.id Y) (fst f b) (along f b 1) (along f b) (along_continuous f b)
    (along_zero f b) (fun _ => rfl)

def secondLink : Diagram (pb f b) Z (cylinder f) Y where
  l := snd f b
  r := retractPath f b
  f := b
  g := snd f (EquivHom.id Y)
  comm p := p.property.2.symm
  norm_eq p := by
    have h := (firstLink f).norm_eq ((retractPath f b).toHom p)
    rw [h]
    change ‖p.val‖ = max ‖p.val.2.2‖ (max ‖p.val.1‖ ‖p.val.2.1‖)
    rw [Prod.norm_def,Prod.norm_def,max_comm ‖p.val.2.2‖,max_assoc]
  onto z d he := by
    let p : (pb f b).alg.carrier := ⟨(d.val.1,d.val.2.1,z),d.property.1,
      (show d.val.2.1 1 = d.val.2.2 from d.property.2).trans he.symm⟩
    exact ⟨p,rfl,Subtype.ext (Prod.ext rfl (Prod.ext rfl d.property.2))⟩

theorem end_surjective : Function.Surjective (snd f (EquivHom.id Y)).toHom := by
  intro y
  let a : C(I,Y.alg.carrier) :=
    ⟨fun t => ((t:ℝ) : 𝕜) • y,
      (RCLike.continuous_ofReal.comp continuous_subtype_val).smul continuous_const⟩
  have h₀ : a 0 = f.toHom 0 := by simp [a]
  have h₁ : a 1 = y := by simp [a]
  exact ⟨⟨(0,a,y),h₀,h₁⟩,rfl⟩

theorem first_path_end :
    (firstLink f).r.comp (Y.ev 1) = snd f (EquivHom.id Y) :=
  EquivHom.ext (fun d => d.property.2)

theorem second_path_start :
    (secondLink f b).r.comp (firstLink f).l = fst f b :=
  EquivHom.ext (fun _ => rfl)

end Bost.MeyerNest.KKCone
