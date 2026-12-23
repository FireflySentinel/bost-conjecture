module

public import Bost.Strict.Coefficients

@[expose] public section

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

theorem spinR_cont : Continuous fun z : Euclid (B 𝕜) × Reduced 𝕜 G X ι => spinR z.1 z.2 := by
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
  exact cont_reduce.comp spin_cont

omit [BottData 𝕜] in
theorem extendRR_cont (x : X) :
    Continuous (extendRR (𝕜 := 𝕜) (G := G) (ι := ι) κ x) := by
  apply continuous_quot_lift
  exact cont_reduce.comp (block_continuous continuous_id continuous_const)

omit [BottData 𝕜] in
theorem extendLR_cont (x : X) :
    Continuous (extendLR (𝕜 := 𝕜) (G := G) (ι := ι) κ x) := by
  apply continuous_quot_lift
  exact cont_reduce.comp (block_continuous continuous_const continuous_id)

omit [BottData 𝕜] in
theorem Rename.actR_cont (r : Rename 𝕜 G ι κ) : Continuous (r.actR (X := X)) := by
  apply continuous_quot_lift
  exact cont_reduce.comp r.cont_apply

variable {D : Type*} [TopologicalSpace D] [MulAction G D]
variable (f : X → D) (hf : ∀ (g : G) x, f (g • x) = g • f x)
include hf

omit [TopologicalSpace X] [TopologicalSpace D] in
theorem spinR_map (v : Euclid (B 𝕜)) (p : Reduced 𝕜 G X ι) :
    map f hf (spinR v p) = spinR v (map f hf p) := by
  induction p using Quotient.inductionOn with | _ p =>
    exact congrArg reduce (show push f hf (spin v p) = spin v (push f hf p) from Subtype.ext rfl)

omit [TopologicalSpace X] [BottData 𝕜] [TopologicalSpace D] in
theorem Rename.actR_map (r : Rename 𝕜 G ι κ) (p : Reduced 𝕜 G X κ) :
    map f hf (r.actR p) = r.actR (map f hf p) := by
  induction p using Quotient.inductionOn with | _ p =>
    exact congrArg reduce (show push f hf (r.apply p) = r.apply (push f hf p) from Subtype.ext rfl)

omit [TopologicalSpace X] [DecidableEq ι] [DecidableEq κ] [BottData 𝕜] [TopologicalSpace D] in
theorem push_block_eq (p : Idems 𝕜 G X ι) (q : Idems 𝕜 G X κ) :
    push f hf (block p q) = block (push f hf p) (push f hf q) := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) rfl)
  rcases i with (i|i)|(i|i) <;> rfl

omit [TopologicalSpace X] [BottData 𝕜] [TopologicalSpace D] in
theorem extendRR_map (x : X) (y : D) (p : Reduced 𝕜 G X ι) :
    map f hf (extendRR κ x p) = extendRR κ y (map f hf p) := by
  induction p using Quotient.inductionOn with | _ p =>
    change reduce (push f hf (block p (idle 𝕜 G κ x))) = reduce (block (push f hf p) (idle 𝕜 G κ y))
    rw [push_block_eq]
    exact reduce_eq.mpr (block_respects ⟨rfl,fun _ _ => rfl⟩ ⟨rfl,fun i hi => (used_base i hi).elim⟩)

omit [TopologicalSpace X] [BottData 𝕜] [TopologicalSpace D] in
theorem extendLR_map (x : X) (y : D) (p : Reduced 𝕜 G X ι) :
    map f hf (extendLR κ x p) = extendLR κ y (map f hf p) := by
  induction p using Quotient.inductionOn with | _ p =>
    change reduce (push f hf (block (idle 𝕜 G κ x) p)) = reduce (block (idle 𝕜 G κ y) (push f hf p))
    rw [push_block_eq]
    exact reduce_eq.mpr (block_respects ⟨rfl,fun i hi => (used_base i hi).elim⟩ ⟨rfl,fun _ _ => rfl⟩)

end Bost.Strict
