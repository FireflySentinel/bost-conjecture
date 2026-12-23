module

public import Bost.CoefficientAssembly.CrossedPointed
public import Bost.Strict.Induce

@[expose] public section

noncomputable section
open scoped Classical Topology
open Topology Bost.Spec Bost.TopK
open Bost.Strict (Orbit Weight Arrow pull)

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    {α : IsometricAction 𝕜 G A}
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G X] [MulAction G Y] [MulAction G Z]
    {ι : Type} [Fintype ι] [DecidableEq ι]

def crossedPush (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (p : CrossedPositioned α X ι) : CrossedPositioned α Y ι :=
  ⟨(f ∘ p.val.1, p.val.2), (mem_crossedEndomorphisms _ _).mpr fun i j g h =>
    (congrArg f ((mem_crossedEndomorphisms _ _).mp p.property i j g h)).trans (hf g _)⟩

theorem continuous_crossedPush (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hc : Continuous f) : Continuous (crossedPush (α := α) (ι := ι) f hf) :=
  ((continuous_pi fun i => hc.comp ((continuous_apply i).comp continuous_subtype_val.fst)).prodMk
    continuous_subtype_val.snd).subtype_mk _

def crossedPushProjection (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    CrossedProjections α X ι → CrossedProjections α Y ι :=
  Quotient.map (crossedPush f hf) fun _ _ h => by
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr h

@[simp] theorem crossedPushProjection_forget (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (p : CrossedProjections α X ι) :
    crossedUnposition (crossedPushProjection f hf p) = crossedUnposition p :=
  Quotient.inductionOn p fun _ => rfl

theorem continuous_crossedPushProjection (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hc : Continuous f) : Continuous (crossedPushProjection (α := α) (ι := ι) f hf) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp (continuous_crossedPush f hf hc))

@[simp] theorem crossedPushProjection_base (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (x : X) :
    crossedPushProjection f hf (crossedBasepoint x : CrossedProjections α X ι) =
      crossedBasepoint (f x) := rfl

@[simp] theorem crossedPushProjection_id (p : CrossedProjections α X ι) :
    crossedPushProjection id (fun _ _ => rfl) p = p :=
  Quotient.inductionOn p fun _ => rfl

theorem crossedPushProjection_comp (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (k : Y → Z) (hk : ∀ (g : G) y, k (g • y) = g • k y) (p : CrossedProjections α X ι) :
    crossedPushProjection k hk (crossedPushProjection f hf p) =
      crossedPushProjection (k ∘ f) (fun g x => (congrArg k (hf g x)).trans (hk g _)) p :=
  Quotient.inductionOn p fun _ => rfl

theorem crossedProjection_eq_of_reference {p q : CrossedProjections α X ι}
    (hp : crossedUnposition p = reference _ _) (hq : crossedUnposition q = reference _ _) :
    p = q := by
  induction p, q using Quotient.inductionOn₂ with
  | _ p q => exact Quotient.sound (Or.inr ⟨hp, hq⟩)

variable {T U : Orbit G}

private theorem continuous_weight_apply :
    Continuous fun w : Weight T X × T.T => w.1.val w.2 := by
  have hc : Continuous (fun w : T.T × Weight T X => w.2.val w.1) :=
    continuous_prod_of_discrete_left.mpr fun t => (continuous_apply t).comp continuous_subtype_val
  exact hc.comp continuous_swap

theorem continuous_crossedWeightPush :
    Continuous fun z : Weight T X × CrossedPositioned α T.T ι =>
      crossedPush z.1.val z.1.property z.2 := by
  apply Continuous.subtype_mk
  refine (continuous_pi fun i => ?_).prodMk (continuous_snd.subtype_val.snd)
  exact continuous_weight_apply.comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd.subtype_val.fst))

abbrev CrossedOrbitRaw (α : IsometricAction 𝕜 G A) (X : Type*) [TopologicalSpace X]
    [MulAction G X] (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Σ T : Orbit G, Weight T X × CrossedPositioned α T.T (ι ⊕ ι)

inductive CrossedOrbitRel (α : IsometricAction 𝕜 G A) (X : Type*) [TopologicalSpace X]
    [MulAction G X] (ι : Type) [Fintype ι] [DecidableEq ι] :
    CrossedOrbitRaw α X ι → CrossedOrbitRaw α X ι → Prop
  | bal {T U : Orbit G} (a : Arrow T U) (v : Weight U X) (p : CrossedPositioned α T.T (ι ⊕ ι)) :
      CrossedOrbitRel α X ι ⟨T, pull a v, p⟩ ⟨U, v, crossedPush a.val a.property p⟩
  | pt (x y : CrossedOrbitRaw α X ι)
      (hx : x.2.2.val.2 = reference _ _) (hy : y.2.2.val.2 = reference _ _) :
      CrossedOrbitRel α X ι x y

abbrev CrossedOrbitCoend (α : IsometricAction 𝕜 G A) (X : Type*) [TopologicalSpace X]
    [MulAction G X] (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Quot (CrossedOrbitRel α X ι)

def crossedOrbitRep (v : Weight T X) (p : CrossedPositioned α T.T (ι ⊕ ι)) :
    CrossedOrbitCoend α X ι :=
  Quot.mk _ ⟨T, (v, p)⟩

theorem continuous_crossedOrbitRep :
    Continuous fun z : Weight T X × CrossedPositioned α T.T (ι ⊕ ι) => crossedOrbitRep z.1 z.2 := by
  change Continuous (Quot.mk _ ∘ (Sigma.mk T : _ → CrossedOrbitRaw α X ι))
  exact continuous_quot_mk.comp continuous_sigmaMk

theorem crossedOrbitRep_bal (a : Arrow T U) (v : Weight U X) (p : CrossedPositioned α T.T (ι ⊕ ι)) :
    crossedOrbitRep (pull a v) p = crossedOrbitRep v (crossedPush a.val a.property p) :=
  Quot.sound (CrossedOrbitRel.bal a v p)

theorem crossedOrbitRep_ref_eq (w : Weight T X) (p : CrossedPositioned α T.T (ι ⊕ ι))
    (v : Weight U X) (q : CrossedPositioned α U.T (ι ⊕ ι))
    (hp : p.val.2 = reference _ _) (hq : q.val.2 = reference _ _) :
    crossedOrbitRep w p = crossedOrbitRep v q :=
  Quot.sound (CrossedOrbitRel.pt _ _ hp hq)

def crossedOrbitCell (v : Weight T X) : CrossedProjections α T.T ι → CrossedOrbitCoend α X ι :=
  Quotient.lift (crossedOrbitRep v) fun p q h => by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · exact Quot.sound (CrossedOrbitRel.pt ⟨T, v, p⟩ ⟨T, v, q⟩ hp hq)

theorem continuous_crossedOrbitCell (v : Weight T X) :
    Continuous (crossedOrbitCell (α := α) (ι := ι) v) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact continuous_crossedOrbitRep.comp (continuous_const.prodMk continuous_id)

theorem crossedOrbitCell_bal (a : Arrow T U) (v : Weight U X) (p : CrossedProjections α T.T ι) :
    crossedOrbitCell (pull a v) p =
      crossedOrbitCell v (crossedPushProjection a.val a.property p) :=
  Quotient.inductionOn p (crossedOrbitRep_bal a v)

def crossedOrbitEval : CrossedOrbitCoend α X ι → CrossedProjections α X ι :=
  Quot.lift (fun x : CrossedOrbitRaw α X ι => Quotient.mk _ (crossedPush x.2.1.val x.2.1.property x.2.2))
    (by
      intro x y h
      cases h with
      | bal a v p => rfl
      | pt x y hx hy => exact Quotient.sound (Or.inr ⟨hx, hy⟩))

theorem continuous_crossedOrbitEval :
    Continuous (crossedOrbitEval (α := α) (X := X) (ι := ι)) := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  exact continuous_sigma_iff.mpr fun _ => continuous_quotient_mk'.comp continuous_crossedWeightPush

@[simp] theorem crossedOrbitEval_cell (v : Weight T X) (p : CrossedProjections α T.T ι) :
    crossedOrbitEval (crossedOrbitCell v p) = crossedPushProjection v.val v.property p :=
  Quotient.inductionOn p fun _ => rfl

def crossedOrbitMap (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    CrossedOrbitCoend α X ι → CrossedOrbitCoend α Y ι :=
  Quot.map (fun x : CrossedOrbitRaw α X ι => ⟨x.1, Strict.Weight.send f hf x.2.1, x.2.2⟩)
    (by
      intro x y h
      cases h with
      | bal a v p => exact CrossedOrbitRel.bal a (Strict.Weight.send f hf v) p
      | pt x y hx hy => exact CrossedOrbitRel.pt _ _ hx hy)

theorem continuous_crossedOrbitMap (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hc : Continuous f) : Continuous (crossedOrbitMap (α := α) (ι := ι) f hf) := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  apply continuous_quot_mk.comp
  apply continuous_sigma_iff.mpr
  intro T
  have hs : Continuous (Strict.Weight.send f hf (T := T)) := by
    apply Continuous.subtype_mk
    exact continuous_pi fun t => hc.comp ((continuous_apply t).comp continuous_subtype_val)
  exact continuous_sigmaMk.comp ((hs.comp continuous_fst).prodMk continuous_snd)

@[simp] theorem crossedOrbitMap_id (p : CrossedOrbitCoend α X ι) :
    crossedOrbitMap id (fun _ _ => rfl) p = p :=
  Quot.inductionOn p fun _ => rfl

theorem crossedOrbitMap_comp (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (k : Y → Z) (hk : ∀ (g : G) y, k (g • y) = g • k y) (p : CrossedOrbitCoend α X ι) :
    crossedOrbitMap k hk (crossedOrbitMap f hf p) =
      crossedOrbitMap (k ∘ f) (fun g x => (congrArg k (hf g x)).trans (hk g _)) p :=
  Quot.inductionOn p fun _ => rfl

theorem crossedOrbitEval_natural (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (p : CrossedOrbitCoend α X ι) :
    crossedOrbitEval (crossedOrbitMap f hf p) =
      crossedPushProjection f hf (crossedOrbitEval p) :=
  Quot.inductionOn p fun _ => rfl

def crossedOrbitCoYoneda (T : Orbit G) :
    CrossedOrbitCoend α T.T ι ≃ₜ CrossedProjections α T.T ι where
  toFun := crossedOrbitEval
  invFun := crossedOrbitCell (Strict.identity T)
  left_inv p := Quot.inductionOn p fun z => (crossedOrbitRep_bal z.2.1 (Strict.identity T) z.2.2).symm
  right_inv p := (crossedOrbitEval_cell _ p).trans (crossedPushProjection_id p)
  continuous_toFun := continuous_crossedOrbitEval
  continuous_invFun := continuous_crossedOrbitCell (Strict.identity T)

structure CrossedOrbitCocone (α : IsometricAction 𝕜 G A) (X : Type*) [TopologicalSpace X]
    [MulAction G X] (ι : Type) [Fintype ι] [DecidableEq ι] (W : Type*) [TopologicalSpace W] where
  run : ∀ T : Orbit G, Weight T X × CrossedPositioned α T.T (ι ⊕ ι) → W
  cont : ∀ T, Continuous (run T)
  balance : ∀ {T U : Orbit G} (a : Arrow T U) (v : Weight U X) (p : CrossedPositioned α T.T (ι ⊕ ι)),
    run T (pull a v, p) = run U (v, crossedPush a.val a.property p)
  reference_eq : ∀ (x y : CrossedOrbitRaw α X ι),
    x.2.2.val.2 = reference _ _ → y.2.2.val.2 = reference _ _ → run x.1 x.2 = run y.1 y.2

variable {W : Type*} [TopologicalSpace W]

def CrossedOrbitCocone.descend (c : CrossedOrbitCocone α X ι W) :
    C(CrossedOrbitCoend α X ι, W) :=
  ⟨Quot.lift (fun x => c.run x.1 x.2) (by
      intro x y h
      cases h with
      | bal a v p => exact c.balance a v p
      | pt x y hx hy => exact c.reference_eq x y hx hy),
    isQuotientMap_quot_mk.continuous_iff.mpr (continuous_sigma_iff.mpr c.cont)⟩

theorem CrossedOrbitCocone.existsUnique_descend (c : CrossedOrbitCocone α X ι W) :
    ∃! f : C(CrossedOrbitCoend α X ι, W), ∀ (T : Orbit G) (v : Weight T X)
        (p : CrossedPositioned α T.T (ι ⊕ ι)), f (crossedOrbitRep v p) = c.run T (v, p) := by
  refine ⟨c.descend, fun _ _ _ => rfl, fun f hf => ?_⟩
  apply ContinuousMap.ext
  intro p
  exact Quot.inductionOn p fun x => hf x.1 x.2.1 x.2.2

end Bost.CoefficientAssembly
