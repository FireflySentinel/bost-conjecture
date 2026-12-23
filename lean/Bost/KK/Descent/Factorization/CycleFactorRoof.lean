module

public import Bost.KK.Descent.Factorization.Roof

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace

namespace Bost.KK.Factorization

open Statement

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {A B X Y K : Obj.{u} 𝕜 G} (p : EquivHom A X) (s : EquivHom X A)
  (hs : ∀ x, p.toHom (s.toHom x)=x) (j : EquivHom A B)
  (k : EquivHom (Kernel.obj p) K) (m : EquivHom Y K) (ell : B ⟶ Y)
  [IsIso (ofHom j)] [IsIso (ofHom m)]

local notation "r" => Kernel.splitRetract p s hs
local notation "i" => Kernel.incl p

include hs in
theorem roof_of_split_hom
    (h₀ : ofHom s≫ofHom j≫ell=0)
    (h₁ : ofHom (i)≫ofHom j≫ell=ofHom k≫inv (ofHom m)) :
    IsRoof ell := by
  have hir := Kernel.incl_splitRetract p s hs
  have hri := Kernel.splitRetract_incl p s hs
  obtain ⟨r',h'ir,h'sr,h'ip,h'ri⟩ := Kernel.splitExact_kernel p s hs
  have e : r'=r := by
    have hr' : r'≫ofHom (i)=𝟙 A-ofHom p≫ofHom s := eq_sub_of_add_eq h'ri
    calc
      r' = (r'≫ofHom (i))≫r := by rw [Category.assoc,hir,Category.comp_id]
      _ = (r≫ofHom (i))≫r := by rw [hr',hri]
      _ = r := by rw [Category.assoc,hir,Category.comp_id]
  subst r'
  have hsp : ofHom s≫ofHom p=𝟙 X := by
    rw [← ofHom_comp,← ofHom_id]
    exact congrArg ofHom (EquivHom.ext hs)
  have hr := splitRetract_roof (i) p s r hir h'sr h'ip hsp h'ri
  have hsum : r≫ofHom (i)+ofHom p≫ofHom s=𝟙 A := by rw [hri,sub_add_cancel]
  have h : ofHom j≫ell=r≫ofHom k≫inv (ofHom m) := by
    calc
      _ = (r≫ofHom (i)+ofHom p≫ofHom s)≫ofHom j≫ell := by rw [hsum,Category.id_comp]
      _ = _ := by rw [Preadditive.add_comp,Category.assoc,Category.assoc,h₀,comp_zero,add_zero,
        h₁]
  have he : ell=inv (ofHom j)≫r≫ofHom k≫inv (ofHom m) := by
    rw [← h,IsIso.inv_hom_id_assoc]
  rw [he]
  exact roof_comp (roof_inv _) (roof_comp hr (roof_comp (roof_ofHom _) (roof_inv _)))

end Bost.KK.Factorization
