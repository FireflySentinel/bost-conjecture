module

public import Bost.Spec.Rotate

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

def zeroOut (y : Idems 𝕜 G X ι) (s : I) : Idems 𝕜 G X ι :=
  ⟨(fun i => Center.hom s (y.val.1 i),base ι _),base_mul,ctrl_base _⟩

def trivial (p : Loops 𝕜 G X ι N) : Loops 𝕜 G X ι N :=
  ⟨⟨fun x => ⟨((p x).val.1,base ι _),base_mul,ctrl_base _⟩,
    (p.val.continuous.subtype_val.fst.prodMk continuous_const).subtype_mk _⟩,fun x hx => by
      apply Subtype.ext
      exact Prod.ext (congrArg (fun a => a.val.1) (p.property x hx)) rfl⟩

def mark (p : Loops 𝕜 G X ι N) : PiN 𝕜 G X ι N := Quotient.mk _ p

omit [Fintype N] in
theorem trivial_null (p : Loops 𝕜 G X ι N) : mark (trivial p) = mark GenLoop.const := by
  refine pi_eq (p := trivial p) (q := GenLoop.const) (fun z => zeroOut (p z.2) z.1) ?_ ?_ ?_ ?_
  · apply cont_idems
    exact (continuous_pi fun i => Center.cont.comp (continuous_fst.prodMk
      ((continuous_apply i).comp (p.val.continuous.comp continuous_snd).subtype_val.fst))).prodMk continuous_const
  · intro x
    exact Subtype.ext (Prod.ext (funext fun i => Center.start _) rfl)
  · intro x
    exact Subtype.ext (Prod.ext (funext fun i => Center.finish _) rfl)
  · intro t x hx
    rw [show p x = origin _ _ _ _ from p.property x hx]
    exact Subtype.ext (Prod.ext (funext fun i => Center.fix _) rfl)

def shuffle (ι : Type) := Equiv.sumSumSumComm ι ι ι ι

def move (y : Idems 𝕜 G X ι) (t : I) : Idems 𝕜 G X (ι ⊕ ι) :=
  ⟨(fun i => Sum.elim y.val.1 y.val.1 (shuffle ι i),
    (rot y.val.2 (base ι _) t).submatrix (shuffle ι) (shuffle ι)),by
    rw [submatrix_mul_equiv,rot_idem y.property.1 base_mul], fun i j g h =>
      rot_ctrl y.property.2 (ctrl_base y.val.1) t _ _ g h⟩

theorem move_base (t : I) : move (origin 𝕜 G X ι) t = origin _ _ _ _ := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    rcases i with (i|i)|(i|i) <;> rfl
  · change (rot (base ι (Ell1 G 𝕜)) (base ι _) t).submatrix _ _ = base (ι ⊕ ι) _
    rw [rot_self]
    unfold base
    rw [← fromBlocks_one (l := ι) (m := ι)]
    apply Matrix.ext
    rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

omit [Center X] in
theorem move_cont {y : V → Idems 𝕜 G X ι} {t : V → I}
    (hy : Continuous y) (ht : Continuous t) : Continuous fun z => move (y z) (t z) := by
  apply cont_idems
  refine Continuous.prodMk (continuous_pi ?_)
    ((rot_cont hy.subtype_val.snd continuous_const
      (continuous_subtype_val.comp ht)).matrix_submatrix (shuffle ι) (shuffle ι))
  intro i
  change Continuous fun z => Sum.elim (y z).val.1 (y z).val.1 (shuffle ι i)
  cases shuffle ι i <;> exact (continuous_apply _).comp hy.subtype_val.fst

def pad (p : Loops 𝕜 G X ι N) (t : I) : Loops 𝕜 G X (ι ⊕ ι) N :=
  ⟨⟨fun x => move (p x) t,move_cont p.val.continuous continuous_const⟩,
    fun x hx => (congrArg (fun y => move y t) (p.property x hx)).trans (move_base t)⟩

omit [Fintype N] in
theorem pad_eq (p : Loops 𝕜 G X ι N) : mark (pad p 0) = mark (pad p 1) :=
  pi_eq (p := pad p 0) (q := pad p 1) (fun z => move (p z.2) z.1)
    (move_cont (p.val.continuous.comp continuous_snd) continuous_fst)
    (fun _ => rfl) (fun _ => rfl)
    (fun t x hx => (congrArg (fun y => move y t) (p.property x hx)).trans (move_base t))

end Bost.Spec
