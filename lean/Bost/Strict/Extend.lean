import Bost.Strict.Rename
open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc
variable [BottData 𝕜]

open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

omit [TopologicalSpace X] [BottData 𝕜] in
theorem Equal.block {p p' : Idems 𝕜 G X ι} {q q' : Idems 𝕜 G X κ}
    (h : Equal p p') (k : Equal q q') (f : X → EFin G) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    Equal (Spec.block p q) (Spec.block p' q') := by
  constructor
  · exact congrArg₂ (fun a b => (fromBlocks a 0 0 b).submatrix (interleave ι κ) (interleave ι κ))
      h.1 k.1
  intro i hi
  have hu := block_live (p := push f hf p) (q := push f hf q) (i := i) hi
  change Sum.elim p.val.1 q.val.1 (interleave ι κ i) =
    Sum.elim p'.val.1 q'.val.1 (interleave ι κ i)
  cases e : interleave ι κ i <;> rw [e] at hu
  · exact h.2 _ hu
  · exact k.2 _ hu

omit [BottData 𝕜] in
theorem Equal.blockY {p p' : Y 𝕜 G ι} {q q' : Y 𝕜 G κ}
    (h : Equal p p') (k : Equal q q') : Equal (Spec.block p q) (Spec.block p' q') :=
  h.block k id (fun _ _ => rfl)

omit [BottData 𝕜] in
theorem Equal.dead {p q : Y 𝕜 G ι} (h : p.val.2 = base ι _) (k : q.val.2 = base ι _) :
    Equal p q := ⟨h.trans k.symm, fun i hi => (used_base i (h ▸ hi)).elim⟩

omit [TopologicalSpace X] [DecidableEq ι] [DecidableEq κ] [BottData 𝕜] in
theorem push_block (f : X → EFin G) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (p : Idems 𝕜 G X ι) (q : Idems 𝕜 G X κ) :
    push f hf (block p q) = block (push f hf p) (push f hf q) := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) rfl)
  rcases i with (i|i)|(i|i) <;> rfl

omit [DecidableEq ι] [DecidableEq κ] [BottData 𝕜] in
theorem block_continuous {Z : Type*} [TopologicalSpace Z] {y : Z → Idems 𝕜 G X ι}
    {z : Z → Idems 𝕜 G X κ} (hy : Continuous y) (hz : Continuous z) :
    Continuous fun v => block (y v) (z v) := by
  apply Continuous.subtype_mk
  refine Continuous.prodMk (continuous_pi ?_)
    ((hy.subtype_val.snd.matrix_fromBlocks continuous_const continuous_const hz.subtype_val.snd).matrix_submatrix
      (interleave ι κ) (interleave ι κ))
  intro i
  change Continuous fun v => Sum.elim (y v).val.1 (z v).val.1 (interleave ι κ i)
  cases interleave ι κ i
  · exact (continuous_apply _).comp hy.subtype_val.fst
  · exact (continuous_apply _).comp hz.subtype_val.fst

/-- The reference idempotent with all labels equal to `x`. -/
def idle (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (κ : Type) [Fintype κ]
    [DecidableEq κ] [MulAction G X] (x : X) : Idems 𝕜 G X κ :=
  ⟨(fun _ => x,base κ _),base_mul,ctrl_base _⟩

def extendR (κ : Type) [Fintype κ] [DecidableEq κ] (x : Coend 𝕜 G (EFin G) ι) :=
  pack ⟨block (rep x).val (origin 𝕜 G (EFin G) κ),
    block_single (rep x).property (single_dead rfl) (Or.inr rfl)⟩

omit [BottData 𝕜] in
theorem extendR_from {T : Orbit G} (t : T.T) (v : Weight T (EFin G))
    (p : Idems 𝕜 G T.T ι) :
    extendR κ (fromOrbit v p) = fromOrbit v (block p (idle 𝕜 G κ t)) := by
  apply eval_injective
  rw [extendR,eval_pack]
  change _ = reduce (push v.val v.property (block p (idle 𝕜 G κ t)))
  rw [push_block]
  exact reduce_eq.mpr ((rep_from v p).blockY (Equal.dead rfl rfl))

omit [BottData 𝕜] in
theorem extendR_cont : Continuous (extendR (𝕜 := 𝕜) (G := G) (ι := ι) κ) := by
  apply descend₀
  rintro T ⟨w⟩
  let t := Classical.arbitrary T.T
  exact ⟨fun p => block p (idle 𝕜 G κ t),block_continuous continuous_id continuous_const,
    fun p q h => h.block ⟨rfl,fun _ _ => rfl⟩ w.val w.property,extendR_from t⟩

omit [BottData 𝕜] in
theorem extendR_pack (p : SingleSpace 𝕜 G ι) (q : Y 𝕜 G κ) (h : q.val.2 = base κ _) :
    extendR κ (pack p) = pack ⟨block p.val q,block_single p.property (single_dead h) (Or.inr h)⟩ := by
  apply eval_injective
  rw [extendR,eval_pack,eval_pack]
  exact reduce_eq.mpr ((rep_equal p).blockY (Equal.dead rfl h))

omit [BottData 𝕜] in
theorem extendR_unit : extendR κ (unitC (𝕜 := 𝕜) (G := G) (ι := ι)) = unitC := by
  rw [unitC,extendR_pack _ (origin _ _ _ _) rfl]
  exact congrArg pack (Subtype.ext block_base)

def extendL (κ : Type) [Fintype κ] [DecidableEq κ] (x : Coend 𝕜 G (EFin G) ι) :=
  pack ⟨block (origin 𝕜 G (EFin G) κ) (rep x).val,
    block_single (single_dead rfl) (rep x).property (Or.inl rfl)⟩

omit [BottData 𝕜] in
theorem extendL_from {T : Orbit G} (t : T.T) (v : Weight T (EFin G))
    (p : Idems 𝕜 G T.T ι) :
    extendL κ (fromOrbit v p) = fromOrbit v (block (idle 𝕜 G κ t) p) := by
  apply eval_injective
  rw [extendL,eval_pack]
  change _ = reduce (push v.val v.property (block (idle 𝕜 G κ t) p))
  rw [push_block]
  exact reduce_eq.mpr ((Equal.dead rfl rfl).blockY (rep_from v p))

omit [BottData 𝕜] in
theorem extendL_cont : Continuous (extendL (𝕜 := 𝕜) (G := G) (ι := ι) κ) := by
  apply descend₀
  rintro T ⟨w⟩
  let t := Classical.arbitrary T.T
  exact ⟨fun p => block (idle 𝕜 G κ t) p,block_continuous continuous_const continuous_id,
    fun p q h => Equal.block ⟨rfl,fun _ _ => rfl⟩ h w.val w.property,extendL_from t⟩

omit [BottData 𝕜] in
theorem extendL_pack (p : SingleSpace 𝕜 G ι) (q : Y 𝕜 G κ) (h : q.val.2 = base κ _) :
    extendL κ (pack p) = pack ⟨block q p.val,block_single (single_dead h) p.property (Or.inl h)⟩ := by
  apply eval_injective
  rw [extendL,eval_pack,eval_pack]
  exact reduce_eq.mpr ((Equal.dead rfl h).blockY (rep_equal p))

omit [BottData 𝕜] in
theorem extendL_unit : extendL κ (unitC (𝕜 := 𝕜) (G := G) (ι := ι)) = unitC := by
  rw [unitC,extendL_pack _ (origin _ _ _ _) rfl]
  exact congrArg pack (Subtype.ext block_base)

end Bost.Strict
