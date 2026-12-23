module

public import Bost.Index.RegularTransforms
public import Mathlib.Algebra.GroupWithZero.Action.End

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff Topology

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
open Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling Bost.LocallyCompact.HaarWords

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) [Countable X]

structure EvalPoint (X : Type*) where
  labels : ℤ → X
  clock : ℤ → ℝ
  marks : Finset ℤ
  jumps : FiniteJumps labels
  openClock : OpenTo 0 clock
  pastMarks : ∀ i ∈ marks, i ≤ (0:ℤ)

def evaluate (f : Form X D) (p : EvalPoint X) : D := f p.labels p.clock p.marks

omit [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [Countable X] in
theorem evalEq_iff {f g : Form X D} : EvalEq f g ↔ evaluate f = evaluate g := by
  constructor
  · intro h; funext p; exact h p.labels p.clock p.marks p.jumps p.openClock p.pastMarks
  · intro h b v I hb hv hI
    exact congrFun h ⟨b,v,I,hb,hv,hI⟩

structure FamilyRep where
  ι : Type
  countι : Countable ι
  family : S.RegularFamily ι

def FamilyRep.evaluate (F : S.FamilyRep) : EvalPoint X → D := Setting.evaluate F.family.eval

def RegularFamily.empty : S.RegularFamily Empty where
  term i := nomatch i
  smooth i := nomatch i
  input i := nomatch i
  degree := 0
  degreeBound i := nomatch i
  summableJets q := by
    refine ⟨fun _ : Empty => (0:ℝ),(hasSum_fintype _).summable,?_,?_⟩
    · intro i; exact Empty.elim i
    · intro i; exact Empty.elim i

def values : AddSubgroup (EvalPoint X → D) where
  carrier := Set.range (FamilyRep.evaluate (S := S))
  zero_mem' := by
    refine ⟨⟨Empty,inferInstance,RegularFamily.empty S⟩,?_⟩
    funext p
    simp [FamilyRep.evaluate,evaluate,RegularFamily.eval]
  add_mem' := by
    rintro x y ⟨F,rfl⟩ ⟨H,rfl⟩
    let := F.countι
    let := H.countι
    refine ⟨⟨F.ι ⊕ H.ι,inferInstance,F.family.sum H.family⟩,?_⟩
    exact evalEq_iff.mp (F.family.sum_eval H.family)
  neg_mem' := by
    rintro x ⟨F,rfl⟩
    let := F.countι
    refine ⟨⟨F.ι,F.countι,F.family.neg⟩,?_⟩
    exact congrArg evaluate F.family.neg_eval

def RegularFamily.value {ι : Type} [Countable ι] (F : S.RegularFamily ι) : S.values :=
  ⟨evaluate F.eval,⟨⟨ι,inferInstance,F⟩,rfl⟩⟩

namespace RegularTransform

variable {S} {τ σ : Type} [Countable τ] [Countable σ]

omit [Countable X] in
theorem map_add_eval (A : S.RegularTransform τ) {ι κ : Type} [Countable ι] [Countable κ]
    (F : S.RegularFamily ι) (H : S.RegularFamily κ) :
    EvalEq (A.operator (F.eval+H.eval)) (A.operator F.eval + A.operator H.eval) := by
  intro b v I hb hv hI
  have hf := A.map_hasSum F hb hv I hI
  have hg := A.map_hasSum H hb hv I hI
  have h := A.map_hasSum (F.sum H) hb hv I hI
  have hsum := HasSum.sum (f := fun i : ι ⊕ κ => A.operator ((F.sum H).term i) b v I) hf hg
  have he := h.unique hsum
  exact (A.congr (F.sum_eval H).symm b v I hb hv hI).trans he

def action (A : S.RegularTransform τ) (x : S.values) : S.values := by
  let F := x.property.choose
  letI := F.countι
  refine ⟨evaluate (A.operator F.family.eval),?_⟩
  exact ⟨⟨τ × F.ι,inferInstance,A.mapFamily F.family⟩,evalEq_iff.mp (A.map_eval F.family)⟩

omit [Countable X] in
theorem action_eq (A : S.RegularTransform τ) (x : S.values) {ι : Type} [Countable ι] (F : S.RegularFamily ι)
    (hx : x.val = evaluate F.eval) : (A.action x).val = evaluate (A.operator F.eval) := by
  change evaluate (A.operator x.property.choose.family.eval) = _
  have he : evaluate x.property.choose.family.eval = evaluate F.eval := x.property.choose_spec.trans hx
  exact evalEq_iff.mp (A.congr (evalEq_iff.mpr he))

omit [Countable X] in
theorem action_eval (A : S.RegularTransform τ) (x : S.values) {ι : Type} [Countable ι] (F : S.RegularFamily ι)
    {f : Form X D} (hx : x.val = evaluate f) (hF : EvalEq F.eval f) :
    (A.action x).val = evaluate (A.operator f) := by
  exact (A.action_eq x F (hx.trans (evalEq_iff.mp hF).symm)).trans (evalEq_iff.mp (A.congr hF))

def hom (A : S.RegularTransform τ) : AddMonoid.End S.values :=
  AddMonoidHom.mk' A.action fun x y => by
    let F := x.property.choose
    let H := y.property.choose
    let := F.countι
    let := H.countι
    have hx : evaluate F.family.eval = x.val := x.property.choose_spec
    have hy : evaluate H.family.eval = y.val := y.property.choose_spec
    have hxy : (x+y).val = evaluate (F.family.eval+H.family.eval) := by
      change x.val+y.val = _
      rw [← hx,← hy]
      rfl
    apply Subtype.ext
    rw [A.action_eval (x+y) (F.family.sum H.family) hxy (F.family.sum_eval H.family),
      show (A.action x + A.action y).val = (A.action x).val+(A.action y).val from rfl,
      A.action_eq x F.family hx.symm,A.action_eq y H.family hy.symm]
    exact evalEq_iff.mp (A.map_add_eval F.family H.family)

omit [Countable X] in
theorem hom_apply_eval (A : S.RegularTransform τ) (x : S.values) {ι : Type} [Countable ι] (F : S.RegularFamily ι)
    {f : Form X D} (hx : x.val = evaluate f) (hF : EvalEq F.eval f) :
    (A.hom x).val = evaluate (A.operator f) := A.action_eval x F hx hF

omit [Countable X] in
theorem hom_comp (A : S.RegularTransform τ) (B : S.RegularTransform σ) :
    (A.comp B).hom = A.hom * B.hom := by
  ext x : 1
  apply Subtype.ext
  let F := x.property.choose
  let := F.countι
  have hx : x.val = evaluate F.family.eval := x.property.choose_spec.symm
  have hy := B.hom_apply_eval x F.family hx (EvalEq.refl _)
  change ((A.comp B).hom x).val = (A.hom (B.hom x)).val
  rw [(A.comp B).hom_apply_eval x F.family hx (EvalEq.refl _),
    A.hom_apply_eval (B.hom x) (B.mapFamily F.family) hy (B.map_eval F.family)]
  rfl

omit [Countable X] in
theorem hom_add (A : S.RegularTransform τ) (B : S.RegularTransform σ) :
    (A.add B).hom = A.hom+B.hom := by
  ext x : 1
  apply Subtype.ext
  let F := x.property.choose
  let := F.countι
  have hx : x.val = evaluate F.family.eval := x.property.choose_spec.symm
  change ((A.add B).hom x).val = (A.hom x).val+(B.hom x).val
  rw [(A.add B).hom_apply_eval x F.family hx (EvalEq.refl _),
    A.hom_apply_eval x F.family hx (EvalEq.refl _),B.hom_apply_eval x F.family hx (EvalEq.refl _)]
  rfl

omit [Countable X] in
theorem hom_neg (A : S.RegularTransform τ) : A.neg.hom = -A.hom := by
  ext x : 1
  apply Subtype.ext
  let F := x.property.choose
  let := F.countι
  have hx : x.val = evaluate F.family.eval := x.property.choose_spec.symm
  change (A.neg.hom x).val = -(A.hom x).val
  rw [A.neg.hom_apply_eval x F.family hx (EvalEq.refl _),A.hom_apply_eval x F.family hx (EvalEq.refl _)]
  rfl

omit [Countable X] in
theorem hom_sub (A : S.RegularTransform τ) (B : S.RegularTransform σ) :
    (A.sub B).hom = A.hom-B.hom := by
  change (A.add B.neg).hom = _
  rw [hom_add,hom_neg,sub_eq_add_neg]

omit [Countable X] in
theorem hom_eq (A : S.RegularTransform τ) (B : S.RegularTransform σ)
    (h : ∀ f, S.FormSmooth f → InputForm 2 f → (∃ d, BoundedDegree d f) →
      (∀ q, ∃ M, 0 ≤ M ∧ UniformJets q M f) → EvalEq (A.operator f) (B.operator f)) :
    A.hom = B.hom := by
  ext x : 1
  apply Subtype.ext
  let F := x.property.choose
  let := F.countι
  have hx : x.val = evaluate F.family.eval := x.property.choose_spec.symm
  rw [A.hom_apply_eval x F.family hx (EvalEq.refl _),B.hom_apply_eval x F.family hx (EvalEq.refl _)]
  exact evalEq_iff.mp (A.lift_eq B h F.family)

end RegularTransform
end Bost.Index.Setting
