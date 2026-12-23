module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.DirectSum.Basic

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum Classical

namespace Bost.Criterion.Haar

universe u v

variable {ι : Type u} {A : ι → AddCommGrpCat.{v}} {B : AddCommGrpCat.{v}}

def isColimit_additive (φ : ∀ i, A i ⟶ B)
    (h : Function.Bijective (DirectSum.toAddMonoid (fun i => (φ i).hom))) :
    IsColimit (Cofan.mk B φ) := by
  let e := AddEquiv.ofBijective _ h
  have he : ∀ i x, e (DirectSum.of (fun i => ↑(A i)) i x) = φ i x := by
    intro i x
    change DirectSum.toAddMonoid (fun i => (φ i).hom) (DirectSum.of _ i x) = _
    rw [DirectSum.toAddMonoid_of]
  let desc := fun t : Cofan A => AddCommGrpCat.ofHom
    ((DirectSum.toAddMonoid (fun i => (t.inj i).hom)).comp e.symm.toAddMonoidHom)
  have fac (t : Cofan A) (i : ι) : φ i ≫ desc t = t.inj i := by
    apply ConcreteCategory.hom_ext
    intro x
    change DirectSum.toAddMonoid (fun i => (t.inj i).hom) (e.symm (φ i x)) = t.inj i x
    rw [← he, e.symm_apply_apply, DirectSum.toAddMonoid_of]
  refine Cofan.IsColimit.mk _ desc fac ?_
  intro t m hm
  have hh : m.hom.comp e.toAddMonoidHom = (desc t).hom.comp e.toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro i x
    change m (e (DirectSum.of _ i x)) = desc t (e (DirectSum.of _ i x))
    rw [he]
    exact ConcreteCategory.congr_hom ((hm i).trans (fac t i).symm) x
  apply ConcreteCategory.hom_ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact DFunLike.congr_fun hh x

end Bost.Criterion.Haar
