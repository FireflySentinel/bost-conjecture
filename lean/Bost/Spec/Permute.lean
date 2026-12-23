module

public import Bost.Spec.Join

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

def reorder (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) (y : Idems 𝕜 G X ι) : Idems 𝕜 G X κ :=
  ⟨(y.val.1 ∘ e.symm,y.val.2.submatrix e.symm e.symm),
    by rw [submatrix_mul_equiv,y.property.1], fun i j g h => y.property.2 _ _ g h⟩

omit [DecidableEq ι] [DecidableEq κ] [Center X] in
theorem reorder_cont (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) {y : V → Idems 𝕜 G X ι} (hy : Continuous y) :
    Continuous fun v => reorder e (y v) := by
  apply cont_idems
  exact (continuous_pi fun i => (continuous_apply (e.symm i)).comp hy.subtype_val.fst).prodMk
    (hy.subtype_val.snd.matrix_submatrix _ _)

def onRight (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :=
  (interleave ι ι).trans ((Equiv.sumCongr (Equiv.refl (ι ⊕ ι)) e).trans (interleave ι κ).symm)

omit [TopologicalSpace X] [DecidableEq ι] [DecidableEq κ] [Center X] in
theorem reorder_block (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) (y z : Idems 𝕜 G X ι) :
    reorder (onRight e) (block y z) = block y (reorder e z) := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    change Sum.elim y.val.1 z.val.1 (interleave ι ι ((onRight e).symm i)) = _
    simp only [onRight,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
    change Sum.elim _ _ _ = Sum.elim _ _ (interleave ι κ i)
    cases interleave ι κ i <;> rfl
  · apply Matrix.ext
    intro i j
    change fromBlocks y.val.2 0 0 z.val.2 (interleave ι ι ((onRight e).symm i))
      (interleave ι ι ((onRight e).symm j)) =
      fromBlocks y.val.2 0 0 (reorder e z).val.2 (interleave ι κ i) (interleave ι κ j)
    simp only [onRight,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
    cases interleave ι κ i <;> cases interleave ι κ j <;> rfl

def permLoop (e : (ι ⊕ ι) ≃ (κ ⊕ κ))
    (he : reorder e (origin 𝕜 G X ι) = origin _ _ _ _) (p : Loops 𝕜 G X ι N) : Loops 𝕜 G X κ N :=
  ⟨⟨fun x => reorder e (p x),reorder_cont e p.val.continuous⟩,
    fun x hx => (congrArg (reorder e) (p.property x hx)).trans he⟩

omit [Fintype N] in
theorem perm_congr (e : (ι ⊕ ι) ≃ (κ ⊕ κ))
    (he : reorder e (origin 𝕜 G X ι) = origin _ _ _ _)
    {p q : Loops 𝕜 G X ι N} (h : mark p = mark q) :
    mark (permLoop e he p) = mark (permLoop e he q) := by
  obtain ⟨H⟩ : GenLoop.Homotopic p q := Quotient.exact h
  exact pi_eq (p := permLoop e he p) (q := permLoop e he q) (fun z => reorder e (H z))
    (reorder_cont e H.continuous)
    (fun x => congrArg (reorder e) (H.apply_zero x))
    (fun x => congrArg (reorder e) (H.apply_one x))
    (fun t x hx => (congrArg (reorder e) ((H.prop' t x hx).trans (p.property x hx))).trans he)

end Bost.Spec
