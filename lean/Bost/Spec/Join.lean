import Bost.Spec.Product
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

/-- The bijection `(ι ⊕ κ) ⊕ (ι ⊕ κ) ≃ (ι ⊕ ι) ⊕ (κ ⊕ κ)`. -/
def interleave (ι κ : Type) := Equiv.sumSumSumComm ι κ ι κ

/-- The block sum of two labelled idempotents. -/
def block (y : Idems 𝕜 G X ι) (z : Idems 𝕜 G X κ) : Idems 𝕜 G X (ι ⊕ κ) :=
  ⟨(fun i => Sum.elim y.val.1 z.val.1 (interleave ι κ i),
    (fromBlocks y.val.2 0 0 z.val.2).submatrix (interleave ι κ) (interleave ι κ)),by
      rw [submatrix_mul_equiv]
      simp [fromBlocks_multiply,y.property.1,z.property.1],
    fun i j g h => y.property.2.fromBlocks z.property.2 _ _ g h⟩

omit [Fintype ι] [Fintype κ] in
theorem base_sum (A : Type*) [Ring A] :
    (fromBlocks (base ι A) 0 0 (base κ A)).submatrix (interleave ι κ) (interleave ι κ) =
      base (ι ⊕ κ) A := by
  unfold base
  rw [← fromBlocks_one (l := ι) (m := κ)]
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

theorem block_base :
    block (origin 𝕜 G X ι) (origin 𝕜 G X κ) = origin _ _ _ _ := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    rcases i with (i|i)|(i|i) <;> rfl
  · exact base_sum (ι := ι) (κ := κ) (Ell1 G 𝕜)

omit [DecidableEq ι] [DecidableEq κ] [Center X] in
theorem block_cont {y : V → Idems 𝕜 G X ι} {z : V → Idems 𝕜 G X κ}
    (hy : Continuous y) (hz : Continuous z) : Continuous fun v => block (y v) (z v) := by
  apply cont_idems
  refine Continuous.prodMk (continuous_pi ?_)
    ((hy.subtype_val.snd.matrix_fromBlocks continuous_const continuous_const hz.subtype_val.snd).matrix_submatrix
      (interleave ι κ) (interleave ι κ))
  intro i
  change Continuous fun v => Sum.elim (y v).val.1 (z v).val.1 (interleave ι κ i)
  cases interleave ι κ i
  · exact (continuous_apply _).comp hy.subtype_val.fst
  · exact (continuous_apply _).comp hz.subtype_val.fst

def join (p : Loops 𝕜 G X ι N) (q : Loops 𝕜 G X κ N) : Loops 𝕜 G X (ι ⊕ κ) N :=
  ⟨⟨fun x => block (p x) (q x),block_cont p.val.continuous q.val.continuous⟩,
    fun x hx => (congrArg₂ block (p.property x hx) (q.property x hx)).trans block_base⟩

omit [Fintype N] in
theorem isSum_join (p : Loops 𝕜 G X ι N) (q : Loops 𝕜 G X κ N) :
    Stage.IsSum p q (join p q) := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩

omit [Fintype N] in
theorem Stage.IsSum.eq {p : Loops 𝕜 G X ι N} {q : Loops 𝕜 G X κ N}
    {u : Loops 𝕜 G X (ι ⊕ κ) N} (h : Stage.IsSum p q u) : u = join p q := by
  apply GenLoop.ext
  intro x
  exact Subtype.ext (Prod.ext (funext (h.2 x)) (Matrix.ext (h.1 x)))

omit [Fintype N] in
theorem join_congr {p p' : Loops 𝕜 G X ι N} {q q' : Loops 𝕜 G X κ N}
    (hp : mark p = mark p') (hq : mark q = mark q') :
    mark (join p q) = mark (join p' q') := by
  obtain ⟨H⟩ : GenLoop.Homotopic p p' := Quotient.exact hp
  obtain ⟨K⟩ : GenLoop.Homotopic q q' := Quotient.exact hq
  exact pi_eq (p := join p q) (q := join p' q') (fun z => block (H z) (K z))
    (block_cont H.continuous K.continuous)
    (fun x => congrArg₂ block (H.apply_zero x) (K.apply_zero x))
    (fun x => congrArg₂ block (H.apply_one x) (K.apply_one x))
    (fun t x hx => (congrArg₂ block ((H.prop' t x hx).trans (p.property x hx))
      ((K.prop' t x hx).trans (q.property x hx))).trans block_base)

end Bost.Spec
