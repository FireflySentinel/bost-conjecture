module

public import Bost.KK.Descent.Factorization.Product

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.Simplicial

open KK KK.Factorization Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B : Obj.{u} ℂ G}

theorem exists_add_of_orthogonal (f g : EquivHom A B)
    (hfg : ∀ a b, f.toHom a * g.toHom b = 0) (hgf : ∀ a b, g.toHom a * f.toHom b = 0) :
    ∃ h : EquivHom A B, (∀ a, h.toHom a = f.toHom a + g.toHom a) ∧
      ofHom h = ofHom f + ofHom g := by
  let μ : EquivHom (prodObj A A) B :=
    ⟨{ toFun := fun a => f.toHom a.1 + g.toHom a.2
       map_zero' := by
         change f.toHom 0 + g.toHom 0 = 0
         rw [map_zero,map_zero,add_zero]
       map_add' := fun a b => by
         change f.toHom (a.1 + b.1) + g.toHom (a.2 + b.2) = _
         rw [map_add,map_add]
         abel
       map_mul' := fun a b => by
         change f.toHom (a.1 * b.1) + g.toHom (a.2 * b.2) =
           (f.toHom a.1 + g.toHom a.2) * (f.toHom b.1 + g.toHom b.2)
         rw [mul_add,add_mul,add_mul,hfg,hgf,map_mul,map_mul,add_zero,zero_add]
       map_smul' := fun r a => by
         change f.toHom (r • a.1) + g.toHom (r • a.2) = r • (f.toHom a.1 + g.toHom a.2)
         rw [map_smul,map_smul,smul_add]
       map_star' := fun a => by
         change f.toHom (star a.1) + g.toHom (star a.2) = star (f.toHom a.1 + g.toHom a.2)
         rw [map_star,map_star,star_add] },
      fun k a => by
        change f.toHom (A.alg.action k a.1) + g.toHom (A.alg.action k a.2) =
          B.alg.action k (f.toHom a.1 + g.toHom a.2)
        rw [f.equivariant,g.equivariant,map_add]⟩
  let θ : EquivHom A (prodObj A A) := prodLift A A (EquivHom.id A) (EquivHom.id A)
  have hl : (prodInl A A).comp μ = f := EquivHom.ext fun a => by
    change f.toHom a + g.toHom 0 = f.toHom a
    rw [map_zero,add_zero]
  have hr : (prodInr A A).comp μ = g := EquivHom.ext fun a => by
    change f.toHom 0 + g.toHom a = g.toHom a
    rw [map_zero,zero_add]
  have h1 : θ.comp (prodFst A A) = EquivHom.id A := EquivHom.ext fun _ => rfl
  have h2 : θ.comp (prodSnd A A) = EquivHom.id A := EquivHom.ext fun _ => rfl
  have hμ : ofHom μ = ofHom (prodFst A A) ≫ ofHom f + ofHom (prodSnd A A) ≫ ofHom g := by
    conv_lhs => rw [← Category.id_comp (ofHom μ),← prod_sum A A]
    rw [Preadditive.add_comp,Category.assoc,Category.assoc,← ofHom_comp (prodInl A A),
      ← ofHom_comp (prodInr A A),hl,hr]
  refine ⟨θ.comp μ,fun _ => rfl,?_⟩
  rw [ofHom_comp,hμ,Preadditive.comp_add,← Category.assoc,← Category.assoc,
    ← ofHom_comp θ,← ofHom_comp θ,h1,h2,ofHom_id,Category.id_comp,Category.id_comp]

theorem exists_sum_of_orthogonal {ι : Type*} (F : Finset ι) (f : ι → EquivHom A B)
    (h : ∀ i k, i ≠ k → ∀ a b, (f i).toHom a * (f k).toHom b = 0) :
    ∃ g : EquivHom A B, (∀ a, g.toHom a = ∑ i ∈ F, (f i).toHom a) ∧
      ofHom g = ∑ i ∈ F, ofHom (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨EquivHom.zero A B,fun a => (Finset.sum_empty).symm,
      (ofHom_zero A B).trans Finset.sum_empty.symm⟩
  | insert i F hi ih =>
    obtain ⟨g,hg,hs⟩ := ih
    have l (a b) : (f i).toHom a * g.toHom b = 0 := by
      rw [hg,Finset.mul_sum]
      exact Finset.sum_eq_zero fun k hk => h i k (fun e => hi (e ▸ hk)) a b
    have r (a b) : g.toHom a * (f i).toHom b = 0 := by
      rw [hg,Finset.sum_mul]
      exact Finset.sum_eq_zero fun k hk => h k i (fun e => hi (e ▸ hk)) a b
    obtain ⟨k,hk,ho⟩ := exists_add_of_orthogonal (f i) g l r
    exact ⟨k,fun a => by rw [hk,hg,Finset.sum_insert hi],by rw [ho,hs,Finset.sum_insert hi]⟩

end Bost.Simplicial
