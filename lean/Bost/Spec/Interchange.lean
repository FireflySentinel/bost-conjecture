module

public import Bost.Spec.Permute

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
open GenLoop

omit [Fintype N] in
theorem interchange (p : Loops 𝕜 G X ι N) :
    mark (join p (const : Loops 𝕜 G X ι N)) = mark (join (const : Loops 𝕜 G X ι N) p) := by
  have h := pad_eq p
  rw [(pad_left p).eq,(pad_right p).eq] at h
  exact (join_congr rfl (trivial_null p).symm).trans (h.trans (join_congr (trivial_null p) rfl))

omit [Fintype N] in
theorem stable_iso {p : Loops 𝕜 G X ι N} {q : Loops 𝕜 G X κ N} (h : Stage.Iso p q) :
    mark (join p (const : Loops 𝕜 G X κ N)) = mark (join (const : Loops 𝕜 G X ι N) q) := by
  obtain ⟨e,hp,hb,hl⟩ := h
  have he : reorder e (origin 𝕜 G X ι) = origin _ _ _ _ := by
    apply Subtype.ext
    refine Prod.ext rfl (Matrix.ext fun i j => ?_)
    simpa only [reorder,origin,Function.comp_apply,submatrix_apply,e.apply_symm_apply] using hb (e.symm i) (e.symm j)
  have hq : ∀ x, reorder e (p x) = q x := by
    intro x
    apply Subtype.ext
    refine Prod.ext (funext fun i => ?_) (Matrix.ext fun i j => ?_)
    · simpa only [reorder,origin,Function.comp_apply,submatrix_apply,e.apply_symm_apply] using hl x (e.symm i)
    · simpa only [reorder,origin,Function.comp_apply,submatrix_apply,e.apply_symm_apply] using hp x (e.symm i) (e.symm j)

  have hr : reorder (onRight e) (origin 𝕜 G X (ι ⊕ ι)) = origin _ _ _ _ := by
    rw [← block_base (ι := ι) (κ := ι),reorder_block,he,block_base]
  have h := perm_congr (onRight e) hr (interchange p)
  have a : permLoop (onRight e) hr (join p (const : Loops 𝕜 G X ι N)) =
      join p (const : Loops 𝕜 G X κ N) := by
    apply GenLoop.ext
    intro x
    change reorder (onRight e) (block (p x) (origin 𝕜 G X ι)) = _
    rw [reorder_block,he]
    rfl
  have b : permLoop (onRight e) hr (join (const : Loops 𝕜 G X ι N) p) =
      join (const : Loops 𝕜 G X ι N) q := by
    apply GenLoop.ext
    intro x
    change reorder (onRight e) (block (origin 𝕜 G X ι) (p x)) = _
    rw [reorder_block,hq]
    rfl
  rwa [a,b] at h

variable [DecidableEq N] [Nonempty N]

omit [Fintype N] in
theorem join_mul (p : Loops 𝕜 G X ι N) (q : Loops 𝕜 G X κ N) :
    mark (join p q) = mark (join p (const : Loops 𝕜 G X κ N)) *
      mark (join (const : Loops 𝕜 G X ι N) q) := by
  let i := Classical.arbitrary N
  have e : transAt i (join (const : Loops 𝕜 G X ι N) q)
      (join p (const : Loops 𝕜 G X κ N)) = join (transAt i const p) (transAt i q const) := by
    apply GenLoop.ext
    intro x
    change _ = block _ _
    simp only [transAt,coe_copy]
    split <;> rfl
  rw [← mark_trans i,e]
  apply join_congr
  · rw [mark_trans]
    exact (mul_one _).symm
  · rw [mark_trans]
    exact (one_mul _).symm

end Bost.Spec
