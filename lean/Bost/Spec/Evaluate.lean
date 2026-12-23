module

public import Bost.Spec.Stage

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
namespace Stage

theorem eval_sum {p : Loops 𝕜 G X ι N} {q : Loops 𝕜 G X κ N} {u : Loops 𝕜 G X (ι ⊕ κ) N}
    (e : IsSum p q u) : (fromLoop u).cls = (fromLoop p).cls + (fromLoop q).cls := by
  rw [← Std.cls_block]
  refine Std.cls_iso ⟨Equiv.refl _, fun z i j => e.1 (encode z) i j, ?_, ?_⟩
  · intro z i j
    rw [(fromLoop u).fixed,Std.fixed]
    rfl
  · intro z i
    refine (e.2 (encode z) i).trans ?_
    rcases i with (i|i)|(i|i) <;> rfl

theorem eval_iso {p : Loops 𝕜 G X ι N} {q : Loops 𝕜 G X κ N}
    (e : Iso p q) : (fromLoop p).cls = (fromLoop q).cls := by
  obtain ⟨e,hp,hq,hl⟩ := e
  exact Std.cls_iso ⟨e,fun v => hp (encode v),fun _ => hq,fun v => hl (encode v)⟩

def map (c : Stage 𝕜 G X N) : Std.K 𝕜 G X (Euclid N) := evalPi c.val

@[simp] theorem map_ofLoop (p : Loops 𝕜 G X ι N) : map (ofLoop p) = (fromLoop p).cls := rfl

theorem respects (x : FreeAbelianGroup (Stage 𝕜 G X N)) (h : Relation 𝕜 G X N x) :
    FreeAbelianGroup.lift map x = 0 := by
  cases h with
  | sum p q u e => simp [gen,eval_sum e]
  | iso p q e => simp [gen,eval_iso e]
  | degen p e =>
    have h : (fromLoop p).f.p = (fromLoop p).f.q := funext fun v => e (encode v)
    simp [gen,Std.cls_degen h]

def eval : Stable 𝕜 G X N →+ Std.K 𝕜 G X (Euclid N) :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift map) (by
    rw [AddSubgroup.closure_le]; exact fun _ h => respects _ h)

@[simp] theorem eval_cls (c : Stage 𝕜 G X N) : eval c.cls = evalPi c.val :=
  (QuotientAddGroup.lift_mk _ _ _).trans (FreeAbelianGroup.lift_apply_of _ _)

end Stage
end Bost.Spec
