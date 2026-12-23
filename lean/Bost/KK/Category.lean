module

public import Bost.KK.Object
public import Bost.KK.Relations
public import Bost.KK.Uniqueness
public import Bost.KK.RealCStar
public import Bost.KK.HomomorphismEquiv
public import Bost.KK.Unit
public import Bost.KK.Associativity
public import Bost.KK.Additivity
public import Bost.KK.Group.AddCommGroup
public import Bost.Statement.Algebra
public import Mathlib.CategoryTheory.Preadditive.Basic

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace

namespace Bost.KK

open Analytic Statement

universe u v

variable (𝕜 : Type) [RCLike 𝕜] (G : Type v) [Group G] [TopologicalSpace G]

variable {𝕜 G}

namespace EquivHom

@[ext] theorem ext {X Y : Obj.{u} 𝕜 G} {f f' : EquivHom X Y} (h : ∀ a, f.toHom a = f'.toHom a) :
    f = f' := by
  cases f
  cases f'
  congr 1
  exact NonUnitalStarAlgHom.ext h

theorem norm_le {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) (a : X.alg.carrier) : ‖f.toHom a‖ ≤ ‖a‖ :=
  RealCStar.norm_map_le Y.admissible.2.1 f.toHom a

def id (X : Obj.{u} 𝕜 G) : EquivHom X X := ⟨NonUnitalStarAlgHom.id 𝕜 _, fun _ _ => rfl⟩

def comp {X Y Z : Obj.{u} 𝕜 G} (f : EquivHom X Y) (f' : EquivHom Y Z) : EquivHom X Z :=
  ⟨f'.toHom.comp f.toHom, fun g a => by
    change f'.toHom (f.toHom _) = _
    rw [f.equivariant, f'.equivariant]
    rfl⟩

end EquivHom

theorem exists_isHomomorphismCycle {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) :
    ∃ c : X.Cycle Y, KasparovCycle.IsHomomorphismCycle f.toHom c.toKasparovCycle :=
  exists_homomorphismCycle Y.admissible.2.1 f.toHom f.norm_le f.equivariant

def homClass {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) : X.Classes Y :=
  Quotient.mk _ (Classical.choose (exists_isHomomorphismCycle f))

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem exists_isKasparovProduct {X Y Z : Obj.{u} 𝕜 G} (x : X.Classes Y) (y : Y.Classes Z) :
    ∃ p : X.Cycle Y × Y.Cycle Z × X.Cycle Z, Quotient.mk _ p.1 = x ∧ Quotient.mk _ p.2.1 = y ∧
      KasparovCycle.IsKasparovProduct p.1.toKasparovCycle p.2.1.toKasparovCycle
        p.2.2.toKasparovCycle := by
  have : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
  have : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
  have : Fact (IsCStar 𝕜 Z.alg.carrier) := ⟨Z.admissible.2.1⟩
  obtain ⟨c, rfl⟩ := Quotient.exists_rep x
  obtain ⟨d, rfl⟩ := Quotient.exists_rep y
  obtain ⟨c', hc', hc⟩ := Uniqueness.exists_isSA_rep c
  obtain ⟨d', hd', hd⟩ := Uniqueness.exists_isSA_rep d
  obtain ⟨e, he⟩ := Uniqueness.exists_isKasparovProduct_cycle c' d' hc hd
  exact ⟨⟨c', d', e⟩, hc', hd', he⟩

def product {X Y Z : Obj.{u} 𝕜 G} (x : X.Classes Y) (y : Y.Classes Z) : X.Classes Z :=
  Quotient.mk _ (Classical.choose (exists_isKasparovProduct x y)).2.2

instance : CategoryStruct (Obj.{u} 𝕜 G) where
  Hom X Y := X.Classes Y
  id X := homClass (EquivHom.id X)
  comp x y := product x y

def cls {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) : X ⟶ Y := Quotient.mk _ c

theorem cls_surjective {X Y : Obj.{u} 𝕜 G} (x : X ⟶ Y) : ∃ c : X.Cycle Y, cls c = x :=
  Quotient.exists_rep x

theorem comp_eq_of_isKasparovProduct {X Y Z : Obj.{u} 𝕜 G} (c : X.Cycle Y) (d : Y.Cycle Z)
    (e : X.Cycle Z)
    (h : KasparovCycle.IsKasparovProduct c.toKasparovCycle d.toKasparovCycle e.toKasparovCycle) :
    cls c ≫ cls d = cls e := by
  have : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
  have : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
  have : Fact (IsCStar 𝕜 Z.alg.carrier) := ⟨Z.admissible.2.1⟩
  have hs := Classical.choose_spec (exists_isKasparovProduct (cls c) (cls d))
  exact Uniqueness.cl_eq_of_isKasparovProduct hs.1 hs.2.1 hs.2.2 h

def ofHom {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) : X ⟶ Y := homClass f

theorem ofHom_eq_of_isHomomorphismCycle {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) (c : X.Cycle Y)
    (h : KasparovCycle.IsHomomorphismCycle f.toHom c.toKasparovCycle) :
    ofHom f = cls c :=
  homomorphismCycle_mk_eq Y.admissible.2.1 (Classical.choose_spec (exists_isHomomorphismCycle f)) h

theorem ofHom_id (X : Obj.{u} 𝕜 G) : ofHom (EquivHom.id X) = 𝟙 X := rfl

theorem ofHom_comp {X Y Z : Obj.{u} 𝕜 G} (f : EquivHom X Y) (f' : EquivHom Y Z) :
    ofHom (f.comp f') = ofHom f ≫ ofHom f' := by
  obtain ⟨e, he, hcl⟩ := exists_isKasparovProduct_homCycle Y.admissible.2.1 X.admissible.2.1
    Z.admissible.2.1 f.toHom f.norm_le f.equivariant
    (homCycle Z.admissible.2.1 f'.toHom f'.norm_le f'.equivariant) (star_zero _)
  rw [ofHom_eq_of_isHomomorphismCycle f _
      (isHomomorphismCycle_homCycle Y.admissible.2.1 f.toHom f.norm_le f.equivariant),
    ofHom_eq_of_isHomomorphismCycle f' _
      (isHomomorphismCycle_homCycle Z.admissible.2.1 f'.toHom f'.norm_le f'.equivariant),
    comp_eq_of_isKasparovProduct _ _ _ he,
    ofHom_eq_of_isHomomorphismCycle (f.comp f') _
      (isHomomorphismCycle_homCycle_homPullback f'.toHom f'.norm_le f'.equivariant
        Z.admissible.2.1 f.toHom f.norm_le f.equivariant)]
  exact hcl.symm

theorem unit_comp {X Y : Obj.{u} 𝕜 G} (x : X ⟶ Y) : 𝟙 X ≫ x = x := by
  obtain ⟨⟨c, d, e⟩, -, rfl, h⟩ := exists_isKasparovProduct (𝟙 X) x
  obtain ⟨e', he', hcl⟩ := exists_isKasparovProduct_homCycle X.admissible.2.1 X.admissible.2.1
    Y.admissible.2.1 (NonUnitalStarAlgHom.id 𝕜 _) (fun _ => le_rfl) (fun _ _ => rfl) d h.2.1
  rw [← ofHom_id, ofHom_eq_of_isHomomorphismCycle (EquivHom.id X) _
    (isHomomorphismCycle_homCycle X.admissible.2.1 (NonUnitalStarAlgHom.id 𝕜 _) (fun _ => le_rfl)
      (fun _ _ => rfl))]
  exact (comp_eq_of_isKasparovProduct _ _ _ he').trans hcl

theorem comp_unit {X Y : Obj.{u} 𝕜 G} (x : X ⟶ Y) : x ≫ 𝟙 Y = x := by
  obtain ⟨⟨d, c, e⟩, rfl, -, h⟩ := exists_isKasparovProduct x (𝟙 Y)
  rw [← ofHom_id, ofHom_eq_of_isHomomorphismCycle (EquivHom.id Y) _
    (isHomomorphismCycle_homCycle Y.admissible.2.1 (NonUnitalStarAlgHom.id 𝕜 _) (fun _ => le_rfl)
      (fun _ _ => rfl))]
  exact comp_eq_of_isKasparovProduct _ _ _ (isKasparovProduct_homCycle_id Y.admissible.2.1 d h.1)

theorem comp_assoc' {W X Y Z : Obj.{u} 𝕜 G} (x : W ⟶ X) (y : X ⟶ Y) (z : Y ⟶ Z) :
    (x ≫ y) ≫ z = x ≫ (y ≫ z) := by
  have : Fact (IsCStar 𝕜 W.alg.carrier) := ⟨W.admissible.2.1⟩
  have : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
  have : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
  have : Fact (IsCStar 𝕜 Z.alg.carrier) := ⟨Z.admissible.2.1⟩
  obtain ⟨⟨c, d, v⟩, hc, hd, hv⟩ := exists_isKasparovProduct x y
  obtain ⟨⟨_, b, _⟩, -, hb, hdb⟩ := exists_isKasparovProduct y z
  obtain ⟨w, hw⟩ := Uniqueness.exists_isKasparovProduct_cycle d b hv.2.1 hdb.2.1
  obtain ⟨f, hf⟩ := Uniqueness.exists_isKasparovProduct_cycle c w hv.1 hw.2.2.1
  obtain ⟨f', hf', hcl⟩ := Associativity.exists_assoc hv hw hf
  subst hc hd hb
  change (cls c ≫ cls d) ≫ cls b = cls c ≫ (cls d ≫ cls b)
  rw [comp_eq_of_isKasparovProduct c d v hv, comp_eq_of_isKasparovProduct d b w hw,
    comp_eq_of_isKasparovProduct v b f' hf', comp_eq_of_isKasparovProduct c w f hf]
  exact hcl.symm

instance : Category (Obj.{u} 𝕜 G) where
  id_comp := unit_comp
  comp_id := comp_unit
  assoc := comp_assoc'

instance (X Y : Obj.{u} 𝕜 G) : AddCommGroup (X ⟶ Y) :=
  Group.addCommGroupOf X.alg.action Y.alg.action Y.admissible.2.1

theorem exists_sa_cls {X Y : Obj.{u} 𝕜 G} (x : X ⟶ Y) :
    ∃ c : X.Cycle Y, cls c = x ∧ Uniqueness.IsSA c := by
  have : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
  have : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
  obtain ⟨c, rfl⟩ := cls_surjective x
  exact Uniqueness.exists_isSA_rep c

theorem cls_add_cls {X Y : Obj.{u} 𝕜 G} (c d : X.Cycle Y) :
    letI : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
    cls c + cls d = cls (Group.sumCycleC c d) := rfl

instance : Preadditive (Obj.{u} 𝕜 G) where
  add_comp X Y Z x x' y := by
    have : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
    have : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
    have : Fact (IsCStar 𝕜 Z.alg.carrier) := ⟨Z.admissible.2.1⟩
    obtain ⟨c, rfl, hc⟩ := exists_sa_cls x
    obtain ⟨c', rfl, hc'⟩ := exists_sa_cls x'
    obtain ⟨d, rfl, hd⟩ := exists_sa_cls y
    obtain ⟨e, he⟩ := Uniqueness.exists_isKasparovProduct_cycle c d hc hd
    obtain ⟨e', he'⟩ := Uniqueness.exists_isKasparovProduct_cycle c' d hc' hd
    rw [comp_eq_of_isKasparovProduct c d e he, comp_eq_of_isKasparovProduct c' d e' he',
      cls_add_cls c c', cls_add_cls e e']
    exact comp_eq_of_isKasparovProduct _ _ _ (sumProductLeft he he')
  comp_add X Y Z x y y' := by
    have : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
    have : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
    have : Fact (IsCStar 𝕜 Z.alg.carrier) := ⟨Z.admissible.2.1⟩
    obtain ⟨c, rfl, hc⟩ := exists_sa_cls x
    obtain ⟨d, rfl, hd⟩ := exists_sa_cls y
    obtain ⟨d', rfl, hd'⟩ := exists_sa_cls y'
    obtain ⟨e, he⟩ := Uniqueness.exists_isKasparovProduct_cycle c d hc hd
    obtain ⟨e', he'⟩ := Uniqueness.exists_isKasparovProduct_cycle c d' hc hd'
    rw [comp_eq_of_isKasparovProduct c d e he, comp_eq_of_isKasparovProduct c d' e' he',
      cls_add_cls d d', cls_add_cls e e']
    exact comp_eq_of_isKasparovProduct _ _ _ (sumProductRight he he')

def StarObj (𝕜 : Type) [RCLike 𝕜] (G : Type v) [Group G] [TopologicalSpace G] :=
  Obj.{u} 𝕜 G

instance (X : StarObj.{u} 𝕜 G) : (X : Obj.{u} 𝕜 G).alg.action.StronglyContinuous :=
  Obj.continuous X

instance (X : StarObj.{u} 𝕜 G) : (X : Obj.{u} 𝕜 G).alg.action.PreservesStar :=
  (X : Obj.{u} 𝕜 G).admissible.1

instance (X : StarObj.{u} 𝕜 G) : SeparableSpace (X : Obj.{u} 𝕜 G).alg.carrier :=
  (X : Obj.{u} 𝕜 G).admissible.2.2

instance : Category (StarObj.{u} 𝕜 G) where
  Hom X Y := EquivHom (X : Obj.{u} 𝕜 G) Y
  id X := EquivHom.id (X : Obj.{u} 𝕜 G)
  comp f f' := EquivHom.comp f f'
  id_comp _ := EquivHom.ext fun _ => rfl
  comp_id _ := EquivHom.ext fun _ => rfl
  assoc _ _ _ := EquivHom.ext fun _ => rfl

def toKK : StarObj.{u} 𝕜 G ⥤ Obj.{u} 𝕜 G where
  obj X := X
  map f := ofHom f
  map_id X := ofHom_id (X : Obj.{u} 𝕜 G)
  map_comp f f' := ofHom_comp f f'

end Bost.KK
