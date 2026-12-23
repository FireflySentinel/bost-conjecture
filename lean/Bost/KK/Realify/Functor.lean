module

public import Bost.KK.Realify.Cycle
public import Bost.KK.Descent.Push
public import Bost.KK.Descent.Factorization
public import Bost.KK.Descent.Factorization.PushProduct

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.KK.Realify

open Analytic Existence Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y Z : Obj.{u} ℂ G}

theorem classMap_ofHom (f : EquivHom X Y) : classMap (ofHom f) = ofHom (hom f) := by
  obtain ⟨c, hc⟩ := exists_isHomomorphismCycle f
  rw [ofHom_eq_of_isHomomorphismCycle f c hc, classMap_cls]
  refine (ofHom_eq_of_isHomomorphismCycle (hom f) (continuousCycle c) ?_).symm
  obtain ⟨U, hs, hi, ha, hp, hg, ho⟩ := hc
  refine ⟨U.restrictScalars ℝ, hs, hi, ha, hp, ?_, ?_⟩
  · change adj c.E.hilbert c.grading = 1
    rw [hg]
    rfl
  · change adj c.E.hilbert c.operator = 0
    rw [ho]
    rfl

theorem classMap_id (X : Obj.{u} ℂ G) : classMap (𝟙 X) = 𝟙 (obj X) := by
  rw [← ofHom_id, classMap_ofHom, ← ofHom_id]
  rfl

private theorem ofHom_comp_pullback {𝕜 : Type} [RCLike 𝕜] {A B C : Obj.{u} 𝕜 G}
    (f : EquivHom A B) (c : B.Cycle C) (hc : star c.operator = c.operator) :
    ofHom f ≫ cls c = cls (c.homPullback f.toHom f.norm_le f.equivariant) := by
  obtain ⟨d, hd, hcl⟩ := exists_isKasparovProduct_homCycle B.admissible.2.1 A.admissible.2.1
    C.admissible.2.1 f.toHom f.norm_le f.equivariant c hc
  rw [ofHom_eq_of_isHomomorphismCycle f _
      (isHomomorphismCycle_homCycle B.admissible.2.1 f.toHom f.norm_le f.equivariant),
    comp_eq_of_isKasparovProduct _ _ _ hd]
  exact hcl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem cycle_selfAdjoint (c : X.Cycle Y) (hc : star c.operator = c.operator) :
    star (continuousCycle c).operator = (continuousCycle c).operator := by
  change star (adj c.E.hilbert c.operator) = adj c.E.hilbert c.operator
  rw [← adj_star, hc]

theorem classMap_left (f : EquivHom X Y) (a : Y ⟶ Z) :
    classMap (ofHom f ≫ a) = ofHom (hom f) ≫ classMap a := by
  obtain ⟨c, rfl, hc⟩ := exists_sa_cls a
  rw [ofHom_comp_pullback _ _ hc, classMap_cls, classMap_cls]
  exact (ofHom_comp_pullback (A := obj X) (B := obj Y) (C := obj Z) (hom f) (continuousCycle c)
    (cycle_selfAdjoint c hc)).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem push_selfAdjoint (p : X.Cycle Y) (q : X.Cycle Z) (f : EquivHom Y Z)
    (h : KasparovCycle.PushWitness p.toKasparovCycle f.toHom q.toKasparovCycle)
    (hp : star p.operator = p.operator) : star q.operator = q.operator := by
  apply Subtype.ext
  apply Amplify.ext_of_T h.dense
  intro e b
  have hp' := p.E.hilbert.isAdjoint_star p.operator
  rw [hp] at hp'
  exact (Amplify.adjoint_T h.inner h.dense (q.E.hilbert.isAdjoint_star q.operator) hp'
    h.operator e b).trans (h.operator e b).symm

private def witness (p : X.Cycle Y) (q : X.Cycle Z) (f : EquivHom Y Z)
    (h : KasparovCycle.PushWitness p.toKasparovCycle f.toHom q.toKasparovCycle) :
    KasparovCycle.PushWitness (continuousCycle p).toKasparovCycle (hom f).toHom
      (continuousCycle q).toKasparovCycle where
  T := (ContinuousLinearMap.restrictScalarsL ℂ Z.alg.carrier q.E.hilbert.V ℝ ℝ).comp
    (h.T.restrictScalars ℝ)
  inner := h.inner
  right := h.right
  dense := by
    refine h.dense.mono (span_le_real ?_)
    rintro c _ ⟨⟨e, b⟩, rfl⟩
    refine ⟨(c • e, b), ?_⟩
    change h.T (c • e) b = c • h.T e b
    rw [map_smul]
    rfl
  rep := h.rep
  grading := h.grading
  act := h.act
  operator := h.operator

theorem classMap_right (a : X ⟶ Y) (f : EquivHom Y Z) :
    classMap (a ≫ ofHom f) = classMap a ≫ ofHom (hom f) := by
  obtain ⟨p, rfl, hp⟩ := exists_sa_cls a
  obtain ⟨q, hq, ⟨h⟩⟩ := exists_push p hp f
  have hP := cycle_selfAdjoint p hp
  have hQ := cycle_selfAdjoint q (push_selfAdjoint p q f h hp)
  have : (obj Z).alg.action.PreservesStar := (obj Z).admissible.1
  have hpq := Factorization.pushWitnessProduct (continuousCycle p).toKasparovCycle (hom f).toHom
    (hom f).norm_le (hom f).equivariant
    (RealCStar.mem_closure_span_mul_star_rclike (obj Z).admissible.2.1)
    (continuousCycle q).toKasparovCycle hP hQ (witness p q f h)
  rw [← hq, classMap_cls, classMap_cls, ofHom_eq_cls_selfHomCycle]
  exact (comp_eq_of_isKasparovProduct (X := obj X) (Y := obj Y) (Z := obj Z) (continuousCycle p)
    (selfHomCycle (hom f)) (continuousCycle q) hpq).symm

theorem classMap_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    classMap (a ≫ b) = classMap a ≫ classMap b := by
  obtain ⟨s⟩ := nonempty_skandalisFactorization a
  have hr : classMap s.inv ≫ ofHom (hom s.θ) = 𝟙 (obj X) := by
    rw [← classMap_right, s.inv_hom, classMap_id]
  have hl : ofHom (hom s.θ) ≫ classMap a = ofHom (hom s.η) := by
    rw [← classMap_left, s.fac, classMap_ofHom]
  have hs : ofHom (hom s.θ) ≫ classMap (a ≫ b) = ofHom (hom s.η) ≫ classMap b := by
    rw [← classMap_left, ← Category.assoc, s.fac, classMap_left]
  calc
    _ = (classMap s.inv ≫ ofHom (hom s.θ)) ≫ classMap (a ≫ b) := by rw [hr, Category.id_comp]
    _ = classMap s.inv ≫ (ofHom (hom s.η) ≫ classMap b) := by rw [Category.assoc, hs]
    _ = classMap a ≫ classMap b := by
      rw [← hl, ← Category.assoc, ← Category.assoc, hr, Category.id_comp]

def functor : Obj.{u} ℂ G ⥤ Obj.{u} ℝ G where
  obj := obj
  map := classMap
  map_id := classMap_id
  map_comp := classMap_comp

end Bost.KK.Realify
