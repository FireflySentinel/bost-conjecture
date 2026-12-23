module

public import Bost.KK.Excision.Splitting
public import Bost.MeyerNest.KKCone.PullbackExact

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits unitInterval

namespace Bost.KK.Excision

open MeyerNest.KKCone

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

section Map

variable {A Q A' Q' : Obj.{u} ℂ G} (p : EquivHom A Q) (p' : EquivHom A' Q')
  (β : EquivHom A A') (γ : EquivHom Q Q') (h : p.comp γ = β.comp p')

def coneMap : EquivHom (obj p) (obj p') :=
  intoCone p' ((MeyerNest.KKCone.proj p).comp β) (fun t => (eval p t).comp γ)
    (fun a => (Factorization.continuous_equivHom γ).comp (eval_continuous p a))
    (fun a => show γ.toHom ((eval p 0).toHom a) = 0 by rw [eval_zero, map_zero])
    (fun a => show γ.toHom ((eval p 1).toHom a) =
        p'.toHom (β.toHom ((MeyerNest.KKCone.proj p).toHom a)) by
      rw [eval_one]
      exact congrArg (fun f : EquivHom A Q' => f.toHom ((MeyerNest.KKCone.proj p).toHom a)) h)

theorem incl_coneMap : (incl p).comp (coneMap p p' β γ h) = γ.susp.comp (incl p') := by
  apply EquivHom.ext
  intro a
  apply ext_obj
  · exact map_zero β.toHom
  · intro t
    change γ.toHom ((eval p t).toHom ((incl p).toHom a)) =
      (eval p' t).toHom ((incl p').toHom (γ.susp.toHom a))
    rw [eval_incl, eval_incl, atTime_susp]

end Map

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

namespace SemiSplit

variable {J A Q : Obj.{u} ℂ G} {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

theorem ofHom_incl_eq : ofHom i = ofHom E.coneInclusion ≫ ofHom (MeyerNest.KKCone.proj p) := by
  rw [← ofHom_comp, E.coneInclusion_proj]

include E in
theorem ofHom_incl_proj : ofHom i ≫ ofHom p = 0 := by
  rw [E.ofHom_incl_eq, Category.assoc, MeyerNest.KKCone.proj_comp, comp_zero]

variable [IsIso (ofHom E.coneInclusion)]

def boundary : Q.susp ⟶ J := ofHom (incl p) ≫ inv (ofHom E.coneInclusion)

theorem boundary_ofHom_incl : E.boundary ≫ ofHom i = 0 := by
  rw [boundary, E.ofHom_incl_eq, Category.assoc, IsIso.inv_hom_id_assoc,
    MeyerNest.KKCone.incl_proj]

theorem susp_boundary : ofHom p.susp ≫ E.boundary = 0 := by
  rw [boundary, ← Category.assoc, susp_incl, zero_comp]

include E in
theorem exact_middle {W : Obj.{u} ℂ G} (x : A ⟶ W) :
    ofHom i ≫ x = 0 ↔ ∃ y : Q ⟶ W, x = ofHom p ≫ y := by
  constructor
  · intro h
    rw [E.ofHom_incl_eq, Category.assoc] at h
    exact factor_proj p x ((cancel_epi (ofHom E.coneInclusion)).mp (h.trans comp_zero.symm))
  · rintro ⟨y, rfl⟩
    rw [← Category.assoc, E.ofHom_incl_proj, zero_comp]

theorem exact_ideal {W : Obj.{u} ℂ G} (a : J ⟶ W) :
    E.boundary ≫ a = 0 ↔ ∃ x : A ⟶ W, a = ofHom i ≫ x := by
  constructor
  · intro h
    rw [boundary, Category.assoc] at h
    obtain ⟨y, hy⟩ := factor_incl_unsusp p _ h
    refine ⟨y, ?_⟩
    rw [E.ofHom_incl_eq, Category.assoc, ← hy, IsIso.hom_inv_id_assoc]
  · rintro ⟨x, rfl⟩
    rw [← Category.assoc, E.boundary_ofHom_incl, zero_comp]

theorem exact_quotient {W : Obj.{u} ℂ G} (b : Q.susp ⟶ W) :
    ofHom p.susp ≫ b = 0 ↔ ∃ a : J ⟶ W, b = E.boundary ≫ a := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := factor_susp_incl p b h
    refine ⟨ofHom E.coneInclusion ≫ d, ?_⟩
    rw [boundary, Category.assoc, IsIso.inv_hom_id_assoc, hd]
  · rintro ⟨a, rfl⟩
    rw [← Category.assoc, E.susp_boundary, zero_comp]

theorem boundary_natural {J' A' Q' : Obj.{u} ℂ G} {i' : EquivHom J' A'} {p' : EquivHom A' Q'}
    (E' : SemiSplit i' p') [IsIso (ofHom E'.coneInclusion)] (α : EquivHom J J')
    (β : EquivHom A A') (γ : EquivHom Q Q') (hi : α.comp i' = i.comp β)
    (hp : p.comp γ = β.comp p') : E.boundary ≫ ofHom α = ofHom γ.susp ≫ E'.boundary := by
  have he : E.coneInclusion.comp (coneMap p p' β γ hp) = α.comp E'.coneInclusion := by
    apply EquivHom.ext
    intro a
    apply ext_obj
    · exact (congrArg (fun f : EquivHom J A' => f.toHom a) hi).symm
    · intro t
      exact map_zero γ.toHom
  have h1 : ofHom E.coneInclusion ≫ ofHom (coneMap p p' β γ hp) =
      ofHom α ≫ ofHom E'.coneInclusion := by
    rw [← ofHom_comp, ← ofHom_comp, he]
  rw [boundary, boundary, ← Category.assoc (ofHom γ.susp), IsIso.eq_comp_inv, Category.assoc,
    Category.assoc, ← h1, IsIso.inv_hom_id_assoc, ← ofHom_comp, incl_coneMap, ofHom_comp]

end SemiSplit

end Bost.KK.Excision
