module

public import Bost.KK.Category

@[expose] public noncomputable section

open scoped unitInterval

namespace Bost.KK.Realify

open Analytic Statement

universe u v w

section Action

variable {G A : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A]
  [IsScalarTower ℝ ℂ A]

abbrev action (α : IsometricAction ℂ G A) : IsometricAction ℝ G A where
  toMonoidHom := α.toMonoidHom
  norm_toMonoidHom := α.norm_toMonoidHom
  smul_toMonoidHom g r a := by
    rw [← algebraMap_smul ℂ r a, α.smul_toMonoidHom, algebraMap_smul]

end Action

theorem span_le_real {V : Type*} [AddCommGroup V] [Module ℂ V] {s : Set V}
    (hs : ∀ c : ℂ, ∀ z ∈ s, c • z ∈ s) :
    (Submodule.span ℂ s : Set V) ⊆ Submodule.span ℝ s := by
  have hc (c : ℂ) (z : V) (hz : z ∈ Submodule.span ℝ s) : c • z ∈ Submodule.span ℝ s := by
    induction hz using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span (hs c z hz)
    | zero => rw [smul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
    | smul r a _ ha =>
      rw [smul_comm]
      exact Submodule.smul_mem _ r ha
  intro z hz
  change z ∈ Submodule.span ℂ s at hz
  change z ∈ Submodule.span ℝ s
  induction hz using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact hc c a ha

section Module

variable {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℂ B]
  [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] (M : HilbertModule.{_, _, w} ℂ B)

abbrev hilbert : HilbertModule.{_, _, w} ℝ B where
  V := M.V
  normedGroup := M.normedGroup
  normedSpace := NormedSpace.complexToReal
  complete := M.complete
  right := (ContinuousLinearMap.restrictScalarsL ℂ M.V M.V ℝ ℝ).comp (M.right.restrictScalars ℝ)
  right_mul := M.right_mul
  right_bound := M.right_bound
  inner := M.inner
  inner_add := M.inner_add
  inner_smul r x y := by
    rw [← algebraMap_smul ℂ r (M.inner x y), ← M.inner_smul]
    exact congrArg (M.inner x) (algebraMap_smul ℂ r y).symm
  inner_right := M.inner_right
  inner_star := M.inner_star
  inner_positive := M.inner_positive
  inner_norm := M.inner_norm
  inner_bound := M.inner_bound

theorem compact {T : M.V →L[ℂ] M.V} (hT : T ∈ M.compactOperators) :
    T.restrictScalars ℝ ∈ (hilbert M).compactOperators := by
  let S : Submodule ℂ (M.V →L[ℂ] M.V) :=
    { carrier := {T | ∀ c : ℂ, (c • T).restrictScalars ℝ ∈ (hilbert M).compactOperators}
      add_mem' := fun {a b} ha hb c => by
        rw [smul_add]
        exact (hilbert M).compactOperators.add_mem (ha c) (hb c)
      zero_mem' := fun c => by
        rw [smul_zero]
        exact (hilbert M).compactOperators.zero_mem
      smul_mem' := fun d a ha c => by
        rw [smul_smul]
        exact ha (c * d) }
  have hS : IsClosed (S : Set (M.V →L[ℂ] M.V)) := by
    let ρ : (M.V →L[ℂ] M.V) → ((hilbert M).V →L[ℝ] (hilbert M).V) := fun T => T.restrictScalars ℝ
    have hρ : Continuous ρ := ContinuousLinearMap.continuous_restrictScalars ℝ
    have h : (S : Set (M.V →L[ℂ] M.V)) = ⋂ c : ℂ,
        (fun T => ρ (c • T)) ⁻¹' ((hilbert M).compactOperators : Set _) := by
      ext T
      simp only [Set.mem_iInter]
      rfl
    rw [h]
    exact isClosed_iInter fun c =>
      (Submodule.isClosed_topologicalClosure _).preimage (hρ.comp (continuous_const_smul c))
  have hle : M.compactOperators ≤ S := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hS
    rintro _ ⟨⟨x, y⟩, rfl⟩ c
    have h : (show (hilbert M).V →L[ℝ] (hilbert M).V from (c • M.rankOne x y).restrictScalars ℝ) =
        (hilbert M).rankOne (c • x) y := by
      apply ContinuousLinearMap.ext
      intro z
      exact (map_smul (M.right (M.inner y z)) c x).symm
    change (show (hilbert M).V →L[ℝ] (hilbert M).V from (c • M.rankOne x y).restrictScalars ℝ) ∈
      (hilbert M).compactOperators
    rw [h]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(c • x, y), rfl⟩)
  have h := hle hT 1
  rwa [one_smul] at h

theorem countablyGenerated (h : M.CountablyGenerated) : (hilbert M).CountablyGenerated := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, hx.mono (span_le_real ?_)⟩
  rintro c z ⟨n, b, rfl⟩
  refine ⟨n, c • b, ?_⟩
  change M.right (c • b) (x n) = c • M.right b (x n)
  rw [map_smul]
  rfl

variable [StarModule ℂ B] [StarModule ℝ B]

def adj (T : M.adjointable) : (hilbert M).adjointable :=
  ⟨T.val.restrictScalars ℝ, (star T).val.restrictScalars ℝ, fun x y => M.isAdjoint_star T x y⟩

theorem adj_star (T : M.adjointable) : adj M (star T) = star (adj M T) :=
  Subtype.ext <| HilbertModule.IsAdjoint.unique (M := hilbert M)
    (T := T.val.restrictScalars ℝ) (fun x y => M.isAdjoint_star T x y)
    ((hilbert M).isAdjoint_star (adj M T))

end Module

section Equivariant

variable {G B : Type*} [Group G] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] {β : IsometricAction ℂ G B}
  (E : EquivariantHilbertModule.{w} β)

abbrev equivariant : EquivariantHilbertModule.{w} (action β) where
  hilbert := hilbert E.hilbert
  act g :=
    { toLinearEquiv := (E.act g).toLinearEquiv.restrictScalars ℝ
      norm_map' := (E.act g).norm_map }
  act_one := E.act_one
  act_mul := E.act_mul
  act_right := E.act_right
  act_inner := E.act_inner

end Equivariant

section Cycle

variable {G A B : Type*} [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℂ A] [NormedSpace ℝ A]
  [IsScalarTower ℝ ℂ A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℂ B] [NormedSpace ℝ B]
  [IsScalarTower ℝ ℂ B] [StarModule ℂ B] [StarModule ℝ B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

abbrev cycle (c : KasparovCycle.{w} α β) : KasparovCycle.{w} (action α) (action β) where
  E := equivariant c.E
  countablyGenerated := countablyGenerated c.E.hilbert c.countablyGenerated
  grading := adj c.E.hilbert c.grading
  grading_star := (adj_star c.E.hilbert c.grading).symm.trans
    (congrArg (adj c.E.hilbert) c.grading_star)
  grading_square := Subtype.ext <|
    congrArg (fun T : c.E.hilbert.adjointable => T.val.restrictScalars ℝ) c.grading_square
  grading_equivariant g := Subtype.ext <|
    congrArg (fun T : c.E.hilbert.adjointable => T.val.restrictScalars ℝ) (c.grading_equivariant g)
  representation :=
    { toFun := fun a => (c.representation a).restrictScalars ℝ
      map_smul' := fun r a => by
        change (c.representation (r • a)).restrictScalars ℝ = r • (c.representation a).restrictScalars ℝ
        rw [← algebraMap_smul ℂ r a, map_smul]
        rfl
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun a b => by rw [map_add]; rfl
      map_mul' := fun a b => by rw [map_mul]; rfl }
  representation_star := c.representation_star
  representation_bound := c.representation_bound
  representation_even a :=
    congrArg (fun T : c.E.hilbert.V →L[ℂ] c.E.hilbert.V => T.restrictScalars ℝ) (c.representation_even a)
  representation_equivariant g a :=
    congrArg (fun T : c.E.hilbert.V →L[ℂ] c.E.hilbert.V => T.restrictScalars ℝ)
      (c.representation_equivariant g a)
  operator := adj c.E.hilbert c.operator
  operator_odd := Subtype.ext <|
    congrArg (fun T : c.E.hilbert.adjointable => T.val.restrictScalars ℝ) c.operator_odd
  compact_commutator a := compact c.E.hilbert (c.compact_commutator a)
  compact_square a := compact c.E.hilbert (c.compact_square a)
  compact_adjoint a := by
    rw [← adj_star]
    exact compact c.E.hilbert (c.compact_adjoint a)
  compact_equivariance g a := compact c.E.hilbert (c.compact_equivariance g a)

end Cycle

section Continuous

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℂ A] [NormedSpace ℝ A]
  [IsScalarTower ℝ ℂ A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℂ B] [NormedSpace ℝ B]
  [IsScalarTower ℝ ℂ B] [StarModule ℂ B] [StarModule ℝ B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

abbrev continuousCycle (c : ContinuousKasparovCycle.{_, _, _, _, w} α β) :
    ContinuousKasparovCycle.{_, _, _, _, w} (action α) (action β) where
  toKasparovCycle := cycle c.toKasparovCycle
  continuous_domain := ⟨fun x => c.continuous_domain.continuous_orbit x⟩
  continuous_codomain := ⟨fun x => c.continuous_codomain.continuous_orbit x⟩
  continuous_module := ⟨fun x => c.continuous_module.continuous_orbit x⟩
  continuous_equivariance_defect a :=
    (ContinuousLinearMap.continuous_restrictScalars ℝ).comp (c.continuous_equivariance_defect a)

def evaluation {P : KasparovCycle.{w} α (sectionAction (J := I) β)} {t : I}
    {c : KasparovCycle.{w} α β} (e : KasparovFiberEvaluation P t c) :
    KasparovFiberEvaluation (show KasparovCycle.{w} (action α) (sectionAction (J := I) (action β))
      from cycle P) t (cycle c) where
  map := e.map.restrictScalars ℝ
  dense := e.dense
  right := e.right
  inner := e.inner
  action := e.action
  grading := e.grading
  representation := e.representation
  operator := e.operator

def homotopy {c d : ContinuousKasparovCycle.{_, _, _, _, w} α β}
    (h : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (continuousCycle c) (continuousCycle d) where
  pathCycle := continuousCycle h.pathCycle
  start := evaluation h.start
  finish := evaluation h.finish

omit [CStarRing A] in
theorem cycle_rel {c d : ContinuousKasparovCycle.{_, _, _, _, w} α β}
    (h : (continuousKasparovHomotopySetoid α β).r c d) :
    (continuousKasparovHomotopySetoid (action α) (action β)).r (continuousCycle c)
      (continuousCycle d) := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (h.map homotopy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

end Continuous

section Object

variable {G : Type v} [Group G] [TopologicalSpace G]

abbrev algebra (B : GAlgebra.{u} ℂ G) : GAlgebra.{u} ℝ G where
  carrier := B.carrier
  normedSpace := B.realSpace
  scalarTower := B.realScalarTower
  smulCommClass := B.realSMulCommClass
  realSpace := B.realSpace
  realTower := ⟨fun r s x => by
    let := B.realSpace
    exact smul_assoc r s x⟩
  realScalarTower := B.realScalarTower
  realSMulCommClass := B.realSMulCommClass
  action := action B.action

abbrev obj (X : Obj.{u} ℂ G) : Obj.{u} ℝ G where
  alg := algebra X.alg
  admissible := by
    refine ⟨⟨fun g a => X.admissible.1.map_star g a⟩, ?_, X.admissible.2.2⟩
    exact RealCStar.isCStar_real (𝕜 := ℂ) (B := X.alg.carrier) X.admissible.2.1
  continuous := ⟨X.continuous.continuous_orbit⟩

def hom {X Y : Obj.{u} ℂ G} (f : EquivHom X Y) : EquivHom (obj X) (obj Y) where
  toHom :=
    { toFun := f.toHom
      map_smul' := fun r a =>
        (congrArg f.toHom (algebraMap_smul ℂ r (show X.alg.carrier from a)).symm).trans
          ((map_smul f.toHom (algebraMap ℝ ℂ r) (show X.alg.carrier from a)).trans
            (algebraMap_smul ℂ r (f.toHom a)))
      map_zero' := map_zero f.toHom
      map_add' := map_add f.toHom
      map_mul' := map_mul f.toHom
      map_star' := map_star f.toHom }
  equivariant := f.equivariant

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def classMap {X Y : Obj.{u} ℂ G} : (X ⟶ Y) → (obj X ⟶ obj Y) :=
  Quotient.map (fun c => continuousCycle c) (fun _ _ h => cycle_rel h)

theorem classMap_cls {X Y : Obj.{u} ℂ G} (c : X.Cycle Y) :
    classMap (cls c) = cls (X := obj X) (Y := obj Y) (continuousCycle c) := rfl

end Object

end Bost.KK.Realify
