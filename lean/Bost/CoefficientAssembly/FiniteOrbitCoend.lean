module

public import Bost.CoefficientAssembly.CrossedOrbit
public import Bost.DL.Orbit
public import Bost.DL.Topology

@[expose] public section

noncomputable section
open scoped Classical Topology
open Topology Bost.Spec Bost.TopK

namespace Bost.CoefficientAssembly

universe u
variable {G : Type u} [Group G]

structure FiniteOrbits (G : Type u) [Group G] where
  T : Type u
  [action : MulAction G T]
  finite_generators : ∃ S : Set T, S.Finite ∧ ∀ t : T, ∃ s ∈ S, ∃ g : G, t = g • s

attribute [instance] FiniteOrbits.action

instance (T : FiniteOrbits G) : TopologicalSpace T.T := ⊥
instance (T : FiniteOrbits G) : DiscreteTopology T.T := ⟨rfl⟩

abbrev FiniteOrbitWeight (T : FiniteOrbits G) (X : Type*) [MulAction G X] :=
  {f : T.T → X // ∀ (g : G) t, f (g • t) = g • f t}

variable {X : Type*} [MulAction G X] {T U : FiniteOrbits G}

def finiteOrbitPull (a : FiniteOrbitWeight T U.T) (v : FiniteOrbitWeight U X) : FiniteOrbitWeight T X :=
  ⟨v.val ∘ a.val, fun g t => (congrArg v.val (a.property g t)).trans (v.property g _)⟩

variable {𝕜 : Type} [RCLike 𝕜] {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev FiniteOrbitRaw (α : IsometricAction 𝕜 G A) (X : Type*) [MulAction G X] [TopologicalSpace X]
    (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Σ T : FiniteOrbits G, FiniteOrbitWeight T X × CrossedPositioned α T.T (ι ⊕ ι)

inductive FiniteOrbitRel (α : IsometricAction 𝕜 G A) (X : Type*) [MulAction G X] [TopologicalSpace X]
    (ι : Type) [Fintype ι] [DecidableEq ι] : FiniteOrbitRaw α X ι → FiniteOrbitRaw α X ι → Prop
  | balance {T U : FiniteOrbits G} (a : FiniteOrbitWeight T U.T) (v : FiniteOrbitWeight U X)
        (p : CrossedPositioned α T.T (ι ⊕ ι)) :
      FiniteOrbitRel α X ι ⟨T, finiteOrbitPull a v, p⟩ ⟨U, v, crossedPush a.val a.property p⟩
  | reference (p q : FiniteOrbitRaw α X ι)
        (hp : p.2.2.val.2 = reference _ _) (hq : q.2.2.val.2 = reference _ _) :
      FiniteOrbitRel α X ι p q

abbrev FiniteOrbitCoend (α : IsometricAction 𝕜 G A) (X : Type*) [MulAction G X] [TopologicalSpace X]
    (ι : Type) [Fintype ι] [DecidableEq ι] := Quot (FiniteOrbitRel α X ι)

def finiteOrbitRep (w : FiniteOrbitWeight T X) (p : CrossedPositioned α T.T (ι ⊕ ι)) :
    FiniteOrbitCoend α X ι := Quot.mk _ ⟨T, w, p⟩

theorem continuous_finiteOrbitRep : Continuous fun z :
    FiniteOrbitWeight T X × CrossedPositioned α T.T (ι ⊕ ι) => finiteOrbitRep z.1 z.2 := by
  change Continuous (Quot.mk _ ∘ (Sigma.mk T : _ → FiniteOrbitRaw α X ι))
  exact continuous_quot_mk.comp continuous_sigmaMk

private theorem continuous_finiteOrbitWeightPush : Continuous fun z :
    FiniteOrbitWeight T X × CrossedPositioned α T.T (ι ⊕ ι) => crossedPush z.1.val z.1.property z.2 := by
  have hc : Continuous fun w : FiniteOrbitWeight T X × T.T => w.1.val w.2 := by
    have he : Continuous fun w : T.T × FiniteOrbitWeight T X => w.2.val w.1 :=
      continuous_prod_of_discrete_left.mpr fun t => (continuous_apply t).comp continuous_subtype_val
    exact he.comp continuous_swap
  apply Continuous.subtype_mk
  refine (continuous_pi fun i => ?_).prodMk (continuous_snd.subtype_val.snd)
  exact hc.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd.subtype_val.fst))

def finiteOrbitEval : FiniteOrbitCoend α X ι → CrossedProjections α X ι :=
  Quot.lift (fun x : FiniteOrbitRaw α X ι => Quotient.mk _ (crossedPush x.2.1.val x.2.1.property x.2.2))
    (by
      intro p q h
      cases h with
      | balance a v p => rfl
      | reference p q hp hq => exact Quotient.sound (Or.inr ⟨hp, hq⟩))

theorem continuous_finiteOrbitEval : Continuous (finiteOrbitEval (α := α) (X := X) (ι := ι)) := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  exact continuous_sigma_iff.mpr fun _ => continuous_quotient_mk'.comp continuous_finiteOrbitWeightPush

@[simp] theorem finiteOrbitEval_rep (w : FiniteOrbitWeight T X) (p : CrossedPositioned α T.T (ι ⊕ ι)) :
    finiteOrbitEval (finiteOrbitRep w p) = Quotient.mk _ (crossedPush w.val w.property p) := rfl

def finiteOrbitCell (w : FiniteOrbitWeight T X) : CrossedProjections α T.T ι → FiniteOrbitCoend α X ι :=
  Quotient.lift (finiteOrbitRep w) fun p q h => by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · exact Quot.sound (FiniteOrbitRel.reference _ _ hp hq)

@[simp] theorem finiteOrbitEval_cell (w : FiniteOrbitWeight T X) (p : CrossedProjections α T.T ι) :
    finiteOrbitEval (finiteOrbitCell w p) = crossedPushProjection w.val w.property p :=
  Quotient.inductionOn p fun _ => rfl

def diagramOrbits (D : DL.Diagram G (ι ⊕ ι)) : FiniteOrbits G where
  T := D.Space
  finite_generators := ⟨Set.range D.marks, Set.finite_range _, fun t => by
    obtain ⟨i, g, he⟩ := D.generated t
    exact ⟨D.marks i, ⟨i, rfl⟩, g, he⟩⟩

def diagramWeight (D : DL.Diagram G (ι ⊕ ι)) (w : DL.Weight X D) :
    FiniteOrbitWeight (diagramOrbits D) X := D.weightEquiv w

omit [TopologicalSpace X] [DecidableEq ι] in
private theorem diagramWeight_marks (D : DL.Diagram G (ι ⊕ ι)) (w : DL.Weight X D) (i : ι ⊕ ι) :
    (diagramWeight D w).val (D.marks i) = w.val i := D.extend_marks w i

def diagramCoeff (D : DL.Diagram G (ι ⊕ ι))
    (p : {m : Matrix (ι ⊕ ι) (ι ⊕ ι) (CrossedProduct α) // m * m = m})
    (h : ∀ i j g, p.val i j g ≠ 0 → (i, g, j) ∈ D.arrows) :
    CrossedPositioned α (diagramOrbits D).T (ι ⊕ ι) :=
  ⟨(D.marks, p), (mem_crossedEndomorphisms _ _).2 fun i j g hne => (D.transport i g j).2 (h i j g hne)⟩

def representative (p : CrossedPositioned α X (ι ⊕ ι)) : FiniteOrbitCoend α X ι :=
  let D := DL.diagram G p.val.1
  finiteOrbitRep (T := diagramOrbits D) (diagramWeight D ⟨p.val.1, Set.Subset.rfl⟩)
    (diagramCoeff D p.val.2 ((mem_crossedEndomorphisms _ _).1 p.property))

private theorem evaluate_representative (p : CrossedPositioned α X (ι ⊕ ι)) :
    finiteOrbitEval (representative p) = Quotient.mk _ p := by
  rw [representative, finiteOrbitEval_rep]
  exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (funext fun i => diagramWeight_marks _ _ i) rfl))

theorem representative_reference (p q : CrossedPositioned α X (ι ⊕ ι))
    (hp : p.val.2 = reference _ _) (hq : q.val.2 = reference _ _) :
    representative p = representative q :=
  Quot.sound (FiniteOrbitRel.reference _ _ hp hq)

def finiteOrbitRepresent : CrossedProjections α X ι → FiniteOrbitCoend α X ι :=
  Quotient.lift representative fun p q h => by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · exact representative_reference p q hp hq

@[simp] theorem finiteOrbitEval_represent (p : CrossedProjections α X ι) :
    finiteOrbitEval (finiteOrbitRepresent p) = p :=
  Quotient.inductionOn p evaluate_representative

private theorem representative_push (w : FiniteOrbitWeight T X) (p : CrossedPositioned α T.T (ι ⊕ ι)) :
    representative (crossedPush w.val w.property p) = finiteOrbitRep w p := by
  let D := DL.diagram G p.val.1
  let E := DL.diagram G (w.val ∘ p.val.1)
  have hDE : D ≤ E := by
    rintro ⟨i, g, j⟩ h
    exact (congrArg w.val h).trans (w.property g _)
  let a : FiniteOrbitWeight (diagramOrbits D) T.T := diagramWeight D ⟨p.val.1, Set.Subset.rfl⟩
  let c : FiniteOrbitWeight (diagramOrbits D) (diagramOrbits E).T := diagramWeight D
    ⟨E.marks, by change D ≤ DL.diagram G (X := E.Space) E.marks; rw [E.diagram_marks]; exact hDE⟩
  let v : FiniteOrbitWeight (diagramOrbits E) X := diagramWeight E ⟨w.val ∘ p.val.1, Set.Subset.rfl⟩
  let P := diagramCoeff D p.val.2 ((mem_crossedEndomorphisms _ _).1 p.property)
  have hweight : finiteOrbitPull c v = finiteOrbitPull a w := by
    apply Subtype.ext
    funext t
    obtain ⟨i, g, rfl⟩ := D.generated t
    change v.val (c.val (g • D.marks i)) = w.val (a.val (g • D.marks i))
    have hc : c.val (D.marks i) = E.marks i := diagramWeight_marks D _ i
    have ha : a.val (D.marks i) = p.val.1 i := diagramWeight_marks D _ i
    have hv : v.val (E.marks i) = w.val (p.val.1 i) := diagramWeight_marks E _ i
    calc
      _ = v.val (g • c.val (D.marks i)) := congrArg v.val (c.property g (D.marks i))
      _ = g • v.val (c.val (D.marks i)) := v.property _ _
      _ = g • w.val (p.val.1 i) := congrArg (g • ·) ((congrArg v.val hc).trans hv)
      _ = w.val (g • a.val (D.marks i)) := (congrArg (g • ·) (congrArg w.val ha)).symm.trans
        (w.property _ _).symm
      _ = _ := (congrArg w.val (a.property g (D.marks i))).symm
  have ha : crossedPush a.val a.property P = p :=
    Subtype.ext (Prod.ext (funext fun i => diagramWeight_marks D _ i) rfl)
  have hc : crossedPush c.val c.property P = diagramCoeff E p.val.2
      ((mem_crossedEndomorphisms _ _).1 (crossedPush w.val w.property p).property) :=
    Subtype.ext (Prod.ext (funext fun i => diagramWeight_marks D _ i) rfl)
  change finiteOrbitRep v _ = _
  exact (congrArg (finiteOrbitRep v) hc.symm).trans <|
    (Quot.sound (FiniteOrbitRel.balance c v P)).symm.trans <|
    (congrArg (fun z => finiteOrbitRep z P) hweight).trans <|
    (Quot.sound (FiniteOrbitRel.balance a w P)).trans (congrArg (finiteOrbitRep w) ha)

@[simp] theorem finiteOrbitRepresent_eval (p : FiniteOrbitCoend α X ι) :
    finiteOrbitRepresent (finiteOrbitEval p) = p :=
  Quot.inductionOn p fun z => representative_push z.2.1 z.2.2

private def chart (D : DL.Diagram G (ι ⊕ ι)) : Set (CrossedPositioned α X (ι ⊕ ι)) :=
  {p | D ≤ DL.diagram G p.val.1 ∧ ∀ i j g, p.val.2.val i j g ≠ 0 → (i, g, j) ∈ D.arrows}

private theorem continuousOn_representative (D : DL.Diagram G (ι ⊕ ι)) [ContinuousConstSMul G X] :
    ContinuousOn (representative (α := α) (X := X) (ι := ι)) (chart D) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let W (p : chart (α := α) (X := X) D) := diagramWeight D ⟨p.val.val.1, p.property.1⟩
  let P (p : chart (α := α) (X := X) D) : CrossedPositioned α (diagramOrbits D).T (ι ⊕ ι) :=
    diagramCoeff (α := α) D p.val.val.2 p.property.2
  have hw : Continuous W := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro t
    obtain ⟨i, g, rfl⟩ := D.generated t
    have h : Continuous fun p : chart (α := α) (X := X) D => p.val.val.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.subtype_val.fst)
    refine (h.const_smul g).congr fun p => ?_
    change g • p.val.val.1 i = (W p).val (g • D.marks i)
    exact (((W p).property g (D.marks i)).trans (congrArg (g • ·) (diagramWeight_marks D _ i))).symm
  have hp : Continuous P :=
    (continuous_const.prodMk (continuous_subtype_val.subtype_val.snd)).subtype_mk _
  refine (continuous_finiteOrbitRep.comp (hw.prodMk hp)).congr fun p => ?_
  apply (Function.LeftInverse.injective (finiteOrbitRepresent_eval (α := α) (X := X) (ι := ι)))
  change finiteOrbitEval (finiteOrbitRep (W p) (P p)) = finiteOrbitEval (representative p.val)
  rw [finiteOrbitEval_rep, evaluate_representative]
  exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (funext fun i => diagramWeight_marks D _ i) rfl))

private theorem chart_closed (D : DL.Diagram G (ι ⊕ ι)) [T2Space X] [ContinuousConstSMul G X] :
    IsClosed (chart (α := α) (X := X) D) := by
  let U (a : (ι ⊕ ι) × G × (ι ⊕ ι)) : Set (CrossedPositioned α X (ι ⊕ ι)) :=
    {p | p.val.1 a.1 = a.2.1 • p.val.1 a.2.2}
  let V (a : (ι ⊕ ι) × G × (ι ⊕ ι)) : Set (CrossedPositioned α X (ι ⊕ ι)) :=
    {p | p.val.2.val a.1 a.2.2 a.2.1 = 0}
  have hl (i : ι ⊕ ι) : Continuous fun p : CrossedPositioned α X (ι ⊕ ι) => p.val.1 i :=
    (continuous_apply i).comp continuous_subtype_val.fst
  have hm : Continuous fun p : CrossedPositioned α X (ι ⊕ ι) => p.val.2.val :=
    continuous_subtype_val.comp continuous_subtype_val.snd
  have hU (a) : IsClosed (U a) := isClosed_eq (hl _) ((hl _).const_smul a.2.1)
  have hV (a) : IsClosed (V a) := isClosed_eq ((CrossedProduct.continuous_eval _).comp (hm.matrix_elem _ _)) continuous_const
  have he : chart (α := α) (X := X) D = (⋂ a ∈ D.arrows, U a) ∩ (⋂ a ∈ D.arrowsᶜ, V a) := by
    ext p
    simp only [chart, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · intro hp
      exact ⟨fun a ha => hp.1 ha, fun a ha => not_ne_iff.mp (fun hz => ha (hp.2 _ _ _ hz))⟩
    · intro hp
      refine ⟨fun a ha => hp.1 a ha, fun i j g hz => ?_⟩
      by_contra hne
      exact hz (hp.2 (i, g, j) hne)
  rw [he]
  exact (isClosed_biInter fun a _ => hU a).inter (isClosed_biInter fun a _ => hV a)

private def diagramTest (p : CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι)) :
    DL.Point ℝ G (EFin G) (ι ⊕ ι) :=
  ⟨(fun i => (p.val.1 i).val, ⟨(0, 0), by simp⟩), by
    intro a ha
    simp [DL.supp, Ell1.zero_apply] at ha⟩

private theorem continuous_diagramTest : Continuous (diagramTest (α := α) (ι := ι)) := by
  apply Continuous.subtype_mk
  have h : Continuous fun p : CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι) =>
      fun i => (p.val.1 i).val := continuous_pi fun i =>
    Proper.cont_val.comp ((continuous_apply i).comp continuous_subtype_val.fst)
  exact h.prodMk continuous_const

private theorem chart_locallyFinite : LocallyFinite (chart (α := α) (X := Proper.Simplex G) (ι := ι)) := by
  intro p
  obtain ⟨U, hU, hf⟩ := DL.locallyFinite_chart (diagramTest p)
  refine ⟨diagramTest ⁻¹' U, continuous_diagramTest.continuousAt hU, hf.subset ?_⟩
  rintro D ⟨q, hq, hqU⟩
  refine ⟨diagramTest q, ⟨fun a ha => ?_, fun a ha => ?_⟩, hqU⟩
  · exact congrArg Proper.Simplex.val (hq.1 ha)
  · simp [diagramTest, DL.supp, Ell1.zero_apply] at ha

private theorem chart_cover :
    (⋃ D, chart (α := α) (X := X) (ι := ι) D) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  exact Set.mem_iUnion.mpr ⟨DL.diagram G p.val.1, Set.Subset.rfl,
    (mem_crossedEndomorphisms _ _).1 p.property⟩

theorem continuous_finiteOrbitRepresent :
    Continuous (finiteOrbitRepresent (α := α) (X := Proper.Simplex G) (ι := ι)) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  change Continuous (representative (α := α) (X := Proper.Simplex G) (ι := ι))
  exact chart_locallyFinite.continuous chart_cover (fun D => chart_closed D)
    (fun D => continuousOn_representative D)

theorem finite_stabilizer_of_finiteOrbitWeight (w : FiniteOrbitWeight T (Proper.Simplex G)) (t : T.T) :
    Finite (MulAction.stabilizer G t) := by
  apply EFin.finite_of_fixed (MulAction.stabilizer G t)
  refine ⟨(w.val t).val, fun g hg => ?_⟩
  have he : g • w.val t = w.val t := (w.property g t).symm.trans
    (congrArg w.val (show g • t = t from hg))
  exact congrArg Proper.Simplex.val he

def finiteOrbitHomeomorph : FiniteOrbitCoend α (Proper.Simplex G) ι ≃ₜ
    CrossedProjections α (Proper.Simplex G) ι where
  toFun := finiteOrbitEval
  invFun := finiteOrbitRepresent
  left_inv := finiteOrbitRepresent_eval
  right_inv := finiteOrbitEval_represent
  continuous_toFun := continuous_finiteOrbitEval
  continuous_invFun := continuous_finiteOrbitRepresent

def singleOrbitFamily (T : Bost.Strict.Orbit G) : FiniteOrbits G where
  T := T.T
  finite_generators := by
    let t := Classical.arbitrary T.T
    refine ⟨{t}, Set.finite_singleton t, fun x => ⟨t, rfl, ?_⟩⟩
    exact T.trans x t

def singleOrbitToFinite : CrossedOrbitCoend α X ι → FiniteOrbitCoend α X ι :=
  Quot.map (fun w : CrossedOrbitRaw α X ι =>
    (⟨singleOrbitFamily w.1, w.2.1, w.2.2⟩ : FiniteOrbitRaw α X ι)) (by
    intro p q h
    cases h with
    | @bal T U a v p =>
      exact FiniteOrbitRel.balance (T := singleOrbitFamily T) (U := singleOrbitFamily U) a v p
    | pt p q hp hq => exact FiniteOrbitRel.reference _ _ hp hq)

theorem continuous_singleOrbitToFinite : Continuous (singleOrbitToFinite (α := α) (X := X) (ι := ι)) := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  exact continuous_sigma_iff.mpr fun T => continuous_finiteOrbitRep (T := singleOrbitFamily T)

@[simp] theorem finiteOrbitEval_singleOrbitToFinite (p : CrossedOrbitCoend α X ι) :
    finiteOrbitEval (singleOrbitToFinite p) = crossedOrbitEval p :=
  Quot.inductionOn p fun _ => rfl

def finiteOrbitCoYoneda (T : FiniteOrbits G) :
    FiniteOrbitCoend α T.T ι ≃ₜ CrossedProjections α T.T ι where
  toFun := finiteOrbitEval
  invFun := Quotient.lift (finiteOrbitRep (T := T) ⟨id, fun _ _ => rfl⟩) fun _ _ h => by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · exact Quot.sound (FiniteOrbitRel.reference _ _ hp hq)
  left_inv p := Quot.inductionOn p fun (p : FiniteOrbitRaw α T.T ι) =>
    (Quot.sound (FiniteOrbitRel.balance p.2.1 (⟨id, fun _ _ => rfl⟩ : FiniteOrbitWeight T T.T) p.2.2)).symm
  right_inv p := Quotient.inductionOn p fun _ => rfl
  continuous_toFun := continuous_finiteOrbitEval
  continuous_invFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_finiteOrbitRep.comp ((continuous_const (y := (⟨id, fun _ _ => rfl⟩ : FiniteOrbitWeight T T.T))).prodMk
      continuous_id))

end Bost.CoefficientAssembly
