module

public import Bost.KK.Descent.Factorization.SplitExact
public import Bost.MeyerNest.KKCone.Basic

@[expose] public noncomputable section

open CategoryTheory Limits

namespace Bost.KK.Factorization

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {I X Y : Obj.{u} 𝕜 G} (i : EquivHom I X) (p : EquivHom X Y) (s : EquivHom Y X)
  (hi : Function.Injective i.toHom)
  (hker : ∀ x, p.toHom x = 0 ↔ ∃ a, i.toHom a = x)
  (hs : ∀ y, p.toHom (s.toHom y) = y)

set_option backward.isDefEq.respectTransparency false

def toKernel : EquivHom I (Kernel.obj p) where
  toHom :=
    { toFun := fun x => ⟨i.toHom x,(hker _).mpr ⟨x,rfl⟩⟩
      map_zero' := Subtype.ext (map_zero i.toHom)
      map_add' a b := Subtype.ext (map_add i.toHom a b)
      map_mul' a b := Subtype.ext (map_mul i.toHom a b)
      map_smul' r a := Subtype.ext (map_smul i.toHom r a)
      map_star' a := Subtype.ext (map_star i.toHom a) }
  equivariant g a := Subtype.ext (i.equivariant g a)

include hi in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem toKernel_bijective : Function.Bijective (toKernel i p hker).toHom := by
  refine ⟨fun a b hab => hi (congrArg Subtype.val hab),?_⟩
  intro x
  obtain ⟨a,ha⟩ := (hker _).mp x.property
  exact ⟨a,Subtype.ext ha⟩

include hi hker hs in
theorem splitExact : ∃ r : X ⟶ I,
    ofHom i ≫ r = 𝟙 _ ∧ ofHom s ≫ r = 0 ∧ ofHom i ≫ ofHom p = 0 ∧
      r ≫ ofHom i + ofHom p ≫ ofHom s = 𝟙 _ := by
  obtain ⟨r,hir,hsr,hip,hri⟩ := Kernel.splitExact_kernel p s hs
  let e := MeyerNest.KKCone.isoOfBijective (toKernel i p hker) (toKernel_bijective i p hi hker)
  have he : e.hom ≫ ofHom (Kernel.incl p) = ofHom i := by
    change ofHom (toKernel i p hker) ≫ ofHom (Kernel.incl p) = _
    rw [← ofHom_comp]
    rfl
  refine ⟨r ≫ e.inv,?_,?_,?_,?_⟩
  · rw [← he,Category.assoc,← Category.assoc (ofHom (Kernel.incl p)),hir,Category.id_comp,e.hom_inv_id]
  · rw [← Category.assoc,hsr,zero_comp]
  · rw [← he,Category.assoc,hip,comp_zero]
  · rw [Category.assoc,← he,e.inv_hom_id_assoc,hri]

end Bost.KK.Factorization
