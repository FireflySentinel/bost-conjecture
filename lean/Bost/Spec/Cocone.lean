import Bost.Spec.Interchange
open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

variable [Center X] [DecidableEq N] [Nonempty N]
open GenLoop

/-- A cocone on the homotopy groups under stabilization by a fixed summand
on the right or on the left. -/
structure Cocone (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Center X]
    (N : Type) [DecidableEq N] [Nonempty N] (A : Type*) [AddCommGroup A] where
  value : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], PiN 𝕜 G X ι N → A
  mul : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p q : PiN 𝕜 G X ι N),
    value (p*q) = value p + value q
  right : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : Loops 𝕜 G X ι N), value (mark (join p (const : Loops 𝕜 G X κ N))) = value (mark p)
  left : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : Loops 𝕜 G X κ N), value (mark (join (const : Loops 𝕜 G X ι N) p)) = value (mark p)

namespace Cocone
variable {A : Type*} [AddCommGroup A] (c : Cocone 𝕜 G X N A)

omit [Fintype N] in
theorem iso {p : Loops 𝕜 G X ι N} {q : Loops 𝕜 G X κ N} (h : Stage.Iso p q) :
    c.value (mark p) = c.value (mark q) := by
  rw [← c.right (κ := κ) p,stable_iso h,c.left]

omit [Fintype N] in
theorem sum {p : Loops 𝕜 G X ι N} {q : Loops 𝕜 G X κ N} {u : Loops 𝕜 G X (ι ⊕ κ) N}
    (h : Stage.IsSum p q u) : c.value (mark u) = c.value (mark p) + c.value (mark q) := by
  rw [h.eq,join_mul,c.mul,c.right,c.left]

omit [Fintype N] in
theorem degen {p : Loops 𝕜 G X ι N} (h : ∀ x, (p x).val.2 = base ι _) :
    c.value (mark p) = 0 := by
  have e : p = trivial p :=
    GenLoop.ext _ _ fun x => Subtype.ext (Prod.ext rfl (h x))
  rw [e,trivial_one]
  have z := c.mul (1 : PiN 𝕜 G X ι N) 1
  rw [one_mul] at z
  exact (add_eq_left.mp z.symm)

omit [Fintype N] [DecidableEq N] [Nonempty N] in
theorem val_mark (p : Loops 𝕜 G X ι N) : (Stage.ofLoop p).val = mark p := rfl

def lift : Stage.Stable 𝕜 G X N →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (fun a => c.value a.val)) (by
    rw [AddSubgroup.closure_le]
    intro x hx
    change FreeAbelianGroup.lift (fun a : Stage 𝕜 G X N => c.value a.val) x = 0
    cases hx with
    | sum p q u h =>
      simp only [Stage.gen,map_sub,FreeAbelianGroup.lift_apply_of,val_mark,map_add,sub_sub,sub_eq_zero]
      exact c.sum h
    | iso p q h =>
      simp only [Stage.gen,map_sub,FreeAbelianGroup.lift_apply_of,val_mark,sub_eq_zero]
      exact c.iso h
    | degen p h =>
      simp only [Stage.gen,FreeAbelianGroup.lift_apply_of,val_mark]
      exact c.degen h)

omit [Fintype N] in
@[simp] theorem lift_apply (p : PiN 𝕜 G X ι N) : c.lift (includePi p) = c.value p :=
  (QuotientAddGroup.lift_mk _ _ _).trans
    (FreeAbelianGroup.lift_apply_of (fun a : Stage 𝕜 G X N => c.value a.val) ⟨ι,p⟩)

theorem unique (f : Stage.Stable 𝕜 G X N →+ A)
    (h : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : PiN 𝕜 G X ι N),
      f (includePi p) = c.value p) : f = c.lift := by
  apply Stage.hom_ext
  intro a
  exact (h a.val).trans (c.lift_apply a.val).symm

end Cocone

def stageCocone : Cocone 𝕜 G X N (Stage.Stable 𝕜 G X N) where
  value p := includePi p
  mul := include_mul
  right := by
    intro ι κ _ _ _ _ p
    have h : (Stage.ofLoop (const : Loops 𝕜 G X κ N)).cls = 0 :=
      Stage.zero_rel (Stage.Relation.degen _ (fun _ => rfl))
    exact (Stage.cls_sum (isSum_join p const)).trans (by rw [h,add_zero]; rfl)
  left := by
    intro ι κ _ _ _ _ p
    have h : (Stage.ofLoop (const : Loops 𝕜 G X ι N)).cls = 0 :=
      Stage.zero_rel (Stage.Relation.degen _ (fun _ => rfl))
    exact (Stage.cls_sum (isSum_join const p)).trans (by rw [h,zero_add]; rfl)

end Bost.Spec
