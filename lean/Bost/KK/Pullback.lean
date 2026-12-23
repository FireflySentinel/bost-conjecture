module

public import Bost.KK.Category
public import Bost.LocallyCompact.KasparovGroupRestriction
public import Bost.Statement.Subgroup

@[expose] public section

noncomputable section
open CategoryTheory

namespace Bost.Analytic.KasparovCycle

variable {𝕜 G H A B C : Type*} [RCLike 𝕜] [Group G] [Group H]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {α : IsometricAction 𝕜 H A} {β : IsometricAction 𝕜 H B} {γ : IsometricAction 𝕜 H C}

omit [CStarRing B] [StarModule 𝕜 B] in
theorem IsHomomorphismCycle.pullbackGroup {φ : B →⋆ₙₐ[𝕜] C} {c : KasparovCycle β γ}
    (h : IsHomomorphismCycle φ c) (q : G →* H) : IsHomomorphismCycle φ (c.pullbackGroup q) := by
  obtain ⟨U, hs, hi, ha, hr, hg, ho⟩ := h
  exact ⟨U, hs, hi, fun g v => ha (q g) v, hr, hg, ho⟩

omit [CStarRing A] in
theorem IsKasparovProduct.pullbackGroup {x : KasparovCycle α β} {y : KasparovCycle β γ}
    {z : KasparovCycle α γ} (h : IsKasparovProduct x y z) (q : G →* H) :
    IsKasparovProduct (x.pullbackGroup q) (y.pullbackGroup q) (z.pullbackGroup q) := by
  obtain ⟨h₁, h₂, h₃, T, hi, hd, hr, hg, ha, hc, P, hP, hpos⟩ := h
  exact ⟨h₁, h₂, h₃, T, hi, hd, hr, hg, fun g => ha (q g), hc, P, hP, hpos⟩

end Bost.Analytic.KasparovCycle

namespace Bost.KK

open Analytic Statement

universe u v v' v''

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} {H : Type v'} {L : Type v''}
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [Group L] [TopologicalSpace L]

namespace Obj

def pullback (q : G →* H) (hq : Continuous q) (X : Obj.{u} 𝕜 H) : Obj.{u} 𝕜 G where
  alg := { carrier := X.alg.carrier, action := X.alg.action.pullbackGroup q }
  admissible := ⟨⟨fun g a => X.admissible.1.map_star (q g) a⟩, X.admissible.2.1, X.admissible.2.2⟩
  continuous := IsometricAction.StronglyContinuous.pullbackGroup X.continuous q hq

@[simp] theorem pullback_carrier (q : G →* H) (hq : Continuous q) (X : Obj.{u} 𝕜 H) :
    (X.pullback q hq).alg.carrier = X.alg.carrier := rfl

@[simp] theorem pullback_action (q : G →* H) (hq : Continuous q) (X : Obj.{u} 𝕜 H) (g : G)
    (a : X.alg.carrier) : (X.pullback q hq).alg.action g a = X.alg.action (q g) a := rfl

theorem pullback_pullback (q : G →* H) (hq : Continuous q) (q' : H →* L) (hq' : Continuous q')
    (X : Obj.{u} 𝕜 L) : (X.pullback q' hq').pullback q hq = X.pullback (q'.comp q) (hq'.comp hq) :=
  rfl

theorem pullback_id (X : Obj.{u} 𝕜 G) : X.pullback (MonoidHom.id G) continuous_id = X := rfl

end Obj

namespace EquivHom

def pullback (q : G →* H) (hq : Continuous q) {X Y : Obj.{u} 𝕜 H} (f : EquivHom X Y) :
    EquivHom (X.pullback q hq) (Y.pullback q hq) :=
  ⟨f.toHom, fun g a => f.equivariant (q g) a⟩

end EquivHom

def Obj.res (K : Subgroup G) (X : Obj.{u} 𝕜 G) : Obj.{u} 𝕜 K :=
  X.pullback K.subtype continuous_subtype_val

theorem Obj.res_action (K : Subgroup G) (X : Obj.{u} 𝕜 G) :
    (X.res K).alg.action = X.alg.action.restrict K.subtype := rfl

theorem Obj.res_action_openSubgroup (K : OpenSubgroup G) (X : Obj.{u} 𝕜 G) :
    (X.res K.toSubgroup).alg.action = subgroupAction X.alg.action K := rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
  [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] [SecondCountableTopology L]

def pullbackClasses (q : G →* H) (hq : Continuous q) {X Y : Obj.{u} 𝕜 H} (x : X ⟶ Y) :
    X.pullback q hq ⟶ Y.pullback q hq :=
  Quotient.map (sa := continuousKasparovHomotopySetoid X.alg.action Y.alg.action)
    (sb := continuousKasparovHomotopySetoid (X.pullback q hq).alg.action (Y.pullback q hq).alg.action)
    (fun c => c.pullbackGroup q hq) (fun c d h => by
    change Relation.EqvGen (fun a b => Nonempty (ContinuousKasparovHomotopy a b)) c d at h
    change Relation.EqvGen (fun a b => Nonempty (ContinuousKasparovHomotopy a b))
      (c.pullbackGroup q hq) (d.pullbackGroup q hq)
    induction h with
    | rel _ _ h => exact Relation.EqvGen.rel _ _ ⟨h.some.pullbackGroup q hq⟩
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂) x

@[simp] theorem pullbackClasses_cls (q : G →* H) (hq : Continuous q) {X Y : Obj.{u} 𝕜 H}
    (c : X.Cycle Y) :
    pullbackClasses q hq (cls c) = cls (X := X.pullback q hq) (Y := Y.pullback q hq)
      (c.pullbackGroup q hq) :=
  rfl

theorem pullbackClasses_ofHom (q : G →* H) (hq : Continuous q) {X Y : Obj.{u} 𝕜 H}
    (f : EquivHom X Y) :
    pullbackClasses q hq (ofHom f) = ofHom (f.pullback q hq) := by
  obtain ⟨c, hc⟩ := exists_isHomomorphismCycle f
  rw [ofHom_eq_of_isHomomorphismCycle f c hc, pullbackClasses_cls,
    ofHom_eq_of_isHomomorphismCycle (f.pullback q hq) (c.pullbackGroup q hq) (hc.pullbackGroup q)]

theorem pullbackClasses_comp (q : G →* H) (hq : Continuous q) {X Y Z : Obj.{u} 𝕜 H}
    (x : X ⟶ Y) (y : Y ⟶ Z) :
    pullbackClasses q hq (x ≫ y) = pullbackClasses q hq x ≫ pullbackClasses q hq y := by
  obtain ⟨⟨c, d, e⟩, hc, hd, he⟩ := exists_isKasparovProduct x y
  change cls c = x at hc
  change cls d = y at hd
  rw [← hc, ← hd, comp_eq_of_isKasparovProduct c d e he, pullbackClasses_cls, pullbackClasses_cls,
    pullbackClasses_cls]
  exact (comp_eq_of_isKasparovProduct _ _ _ (he.pullbackGroup q)).symm

def pullback (q : G →* H) (hq : Continuous q) : Obj.{u} 𝕜 H ⥤ Obj.{u} 𝕜 G where
  obj X := X.pullback q hq
  map x := pullbackClasses q hq x
  map_id X := by
    change pullbackClasses q hq (ofHom (EquivHom.id X)) = ofHom (EquivHom.id (X.pullback q hq))
    rw [pullbackClasses_ofHom]
    rfl
  map_comp x y := pullbackClasses_comp q hq x y

@[simp] theorem pullback_obj (q : G →* H) (hq : Continuous q) (X : Obj.{u} 𝕜 H) :
    (pullback q hq).obj X = X.pullback q hq := rfl

theorem pullback_map_cls (q : G →* H) (hq : Continuous q) {X Y : Obj.{u} 𝕜 H} (c : X.Cycle Y) :
    (pullback q hq).map (cls c) = cls (X := X.pullback q hq) (Y := Y.pullback q hq)
      (c.pullbackGroup q hq) := rfl

theorem pullback_map_ofHom (q : G →* H) (hq : Continuous q) {X Y : Obj.{u} 𝕜 H}
    (f : EquivHom X Y) : (pullback q hq).map (ofHom f) = ofHom (f.pullback q hq) :=
  pullbackClasses_ofHom q hq f

theorem pullback_comp (q : G →* H) (hq : Continuous q) (q' : H →* L) (hq' : Continuous q') :
    pullback.{u} (𝕜 := 𝕜) q' hq' ⋙ pullback.{u} q hq = pullback.{u} (q'.comp q) (hq'.comp hq) :=
  CategoryTheory.Functor.ext (fun X => Obj.pullback_pullback q hq q' hq' X) fun X Y x => by
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    rw [Category.id_comp]
    erw [Category.comp_id]
    obtain ⟨c, rfl⟩ := cls_surjective x
    rfl

instance pullback_additive (q : G →* H) (hq : Continuous q) :
    (pullback.{u} (𝕜 := 𝕜) q hq).Additive where
  map_add := by
    intro X Y f g
    obtain ⟨c, rfl⟩ := cls_surjective f
    obtain ⟨d, rfl⟩ := cls_surjective g
    rw [cls_add_cls, pullback_map_cls, pullback_map_cls, pullback_map_cls]
    let : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
    let : Fact (IsCStar 𝕜 (Y.pullback q hq).alg.carrier) := ⟨(Y.pullback q hq).admissible.2.1⟩
    have e : Group.CycleEquiv ((Group.sumCycleC c d).pullbackGroup q hq).toKasparovCycle
        (Group.sumCycleC (c.pullbackGroup q hq) (d.pullbackGroup q hq)).toKasparovCycle :=
      ⟨ContinuousLinearEquiv.refl 𝕜 _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    exact e.mk_eq.trans (cls_add_cls (X := X.pullback q hq) (Y := Y.pullback q hq)
      (c.pullbackGroup q hq) (d.pullbackGroup q hq)).symm

instance secondCountableTopology_subgroup (K : Subgroup G) : SecondCountableTopology K :=
  TopologicalSpace.Subtype.secondCountableTopology (K : Set G)

def res (K : Subgroup G) [LocallyCompactSpace K] : Obj.{u} 𝕜 G ⥤ Obj.{u} 𝕜 K :=
  pullback K.subtype continuous_subtype_val

@[simp] theorem res_obj (K : Subgroup G) [LocallyCompactSpace K] (X : Obj.{u} 𝕜 G) :
    (res K).obj X = X.res K := rfl

instance res_additive (K : Subgroup G) [LocallyCompactSpace K] : (res.{u} (𝕜 := 𝕜) K).Additive :=
  pullback_additive _ _

end Bost.KK
