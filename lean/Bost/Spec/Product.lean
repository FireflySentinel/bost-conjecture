module

public import Bost.Spec.Pad

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

variable [Center X]

omit [Fintype N] in
theorem pad_left (p : Loops 𝕜 G X ι N) : Stage.IsSum p (trivial p) (pad p 0) := by
  refine ⟨fun x i j => ?_,fun _ _ => rfl⟩
  exact congrArg (fun m => m (shuffle ι i) (shuffle ι j))
    (rot_zero (p x).val.2 (base ι (Ell1 G 𝕜)))

omit [Fintype N] in
theorem pad_right (p : Loops 𝕜 G X ι N) : Stage.IsSum (trivial p) p (pad p 1) := by
  refine ⟨fun x i j => ?_,fun _ _ => rfl⟩
  exact congrArg (fun m => m (shuffle ι i) (shuffle ι j))
    (rot_one (p x).val.2 (base ι (Ell1 G 𝕜)))

open GenLoop
variable [DecidableEq N]
omit [Fintype N] in
theorem trans_sum (i : N) {p p' q q' : Loops 𝕜 G X ι N}
    {u u' : Loops 𝕜 G X (ι ⊕ ι) N} (h : Stage.IsSum p q u) (h' : Stage.IsSum p' q' u') :
    Stage.IsSum (transAt i p p') (transAt i q q') (transAt i u u') := by
  constructor
  · intro x j k
    simp only [transAt,coe_copy]
    split <;> first | exact h.1 _ j k | exact h'.1 _ j k
  · intro x j
    simp only [transAt,coe_copy]
    split <;> first | exact h.2 _ j | exact h'.2 _ j

def includePi (y : PiN 𝕜 G X ι N) : Stage.Stable 𝕜 G X N :=
  Stage.cls ⟨ι,y⟩

variable [Nonempty N]

omit [Fintype N] in
theorem mark_trans (i : N) (p q : Loops 𝕜 G X ι N) :
    mark (transAt i p q) = mark q * mark p :=
  (HomotopyGroup.mul_spec (i := i) (p := q) (q := p)).symm

omit [Fintype N] in
theorem trivial_one (p : Loops 𝕜 G X ι N) : mark (trivial p) = 1 :=
  (trivial_null p).trans HomotopyGroup.one_def.symm

omit [Fintype N] in
theorem include_mul (p q : PiN 𝕜 G X ι N) :
    includePi (p * q) = includePi p + includePi q := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      let i := Classical.arbitrary N
      have e : ∀ (p q : Loops 𝕜 G X ι N) (u : Loops 𝕜 G X (ι ⊕ ι) N), Stage.IsSum p q u →
          includePi (mark u) = includePi (mark p) + includePi (mark q) :=
        fun _ _ _ h => Stage.cls_sum h
      have h := e _ _ _ (trans_sum i (pad_left q) (pad_right p))
      have k := e _ _ _ (trans_sum i (pad_left q) (pad_left p))
      rw [mark_trans,mark_trans,mark_trans,trivial_one,trivial_one,one_mul,mul_one,← pad_eq p] at h
      rw [mark_trans,mark_trans,mark_trans,trivial_one,trivial_one,one_mul,h] at k
      have z : includePi (1 : PiN 𝕜 G X ι N) = 0 :=
        Stage.zero_rel (Stage.Relation.degen (GenLoop.const : Loops 𝕜 G X ι N) (fun _ => rfl))
      rw [z,add_zero,add_comm] at k
      exact k.symm

end Bost.Spec
