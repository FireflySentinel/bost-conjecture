module

public import Bost.KK.Complexify.ClassMap
public import Bost.KK.Unit

public noncomputable section
open CategoryTheory

namespace Bost.KK.Complexify

open Analytic Existence Statement

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z : Obj.{u} ℝ G}

private theorem cycle_eq {A B : Obj.{u} ℂ G} {c d : A.Cycle B}
    (hE : c.E=d.E) (hg : c.grading ≍ d.grading) (hr : c.representation ≍ d.representation)
    (ho : c.operator ≍ d.operator) : c=d := by
  cases c with
  | mk c _ _ _ _ =>
    cases d with
    | mk d _ _ _ _ =>
      cases c
      cases d
      cases hE
      cases hg
      cases hr
      cases ho
      rfl

theorem complexify_selfAdjoint (c : X.Cycle Y) (hc : star c.operator=c.operator) :
    star (CKCycle.complexify (compat X) (compat Y) c).operator =
      (CKCycle.complexify (compat X) (compat Y) c).operator := by
  change star (cadj (D:=asData (form Y)) c.operator)=cadj c.operator
  rw [star_cadj,hc]

theorem complexify_pullback (f : EquivHom X Y) (c : Y.Cycle Z) :
    CKCycle.complexify (compat X) (compat Z) (c.homPullback f.toHom f.norm_le f.equivariant) =
      (CKCycle.complexify (compat Y) (compat Z) c).homPullback (complexHom f).toHom
        (complexHom f).norm_le (complexHom f).equivariant := by
  refine cycle_eq ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · apply heq_of_eq
    apply NonUnitalAlgHom.ext
    intro x
    change crep (D:=asData (form Z)) (asData (form X))
      (c.representation.comp f.toHom.toNonUnitalAlgHom) x =
      crep (D:=asData (form Z)) (asData (form Y)) c.representation ((complexHom f).toHom x)
    rw [crep_apply,crep_apply]
    change cmap (D:=asData (form Z)) (c.representation (f.toHom ((form X).re x))) + _ =
      cmap (D:=asData (form Z)) (c.representation ((form Y).re ((complexHom f).toHom x))) + _
    rw [complexHom_re]
    congr 1
    change Complex.I • cmap (D:=asData (form Z)) (c.representation (f.toHom ((form X).im x))) =
      Complex.I • cmap (D:=asData (form Z)) (c.representation ((form Y).im ((complexHom f).toHom x)))
    rw [complexHom_im]
  · rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

private theorem ofHom_comp_pullback {𝕜 : Type} [RCLike 𝕜] {A B C : Obj.{u} 𝕜 G}
    (f : EquivHom A B) (c : B.Cycle C) (hc : star c.operator=c.operator) :
    ofHom f ≫ cls c=cls (c.homPullback f.toHom f.norm_le f.equivariant) := by
  obtain ⟨d,hd,hcl⟩ := exists_isKasparovProduct_homCycle B.admissible.2.1 A.admissible.2.1 C.admissible.2.1
    f.toHom f.norm_le f.equivariant c hc
  rw [ofHom_eq_of_isHomomorphismCycle f _ (isHomomorphismCycle_homCycle B.admissible.2.1 f.toHom f.norm_le f.equivariant),
    comp_eq_of_isKasparovProduct _ _ _ hd]
  exact hcl

theorem classMap_left (f : EquivHom X Y) (a : Y ⟶ Z) :
    classMap (ofHom f ≫ a)=ofHom (complexHom f) ≫ classMap a := by
  obtain ⟨c,rfl,hc⟩ := exists_sa_cls a
  rw [ofHom_comp_pullback _ _ hc,classMap_cls,complexify_pullback,classMap_cls]
  exact (ofHom_comp_pullback _ _ (complexify_selfAdjoint c hc)).symm

end Bost.KK.Complexify
