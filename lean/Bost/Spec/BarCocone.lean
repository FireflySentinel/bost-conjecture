module

public import Bost.Spec.BarMul

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open DL ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

open scoped Classical
open GenLoop
variable [BottData 𝕜]
def addRight (κ : Type) [Fintype κ] [DecidableEq κ] (p : BarLoop 𝕜 G ι N) :=
  writeLoop (join (readLoop p) (const : Loops 𝕜 G (EFin G) κ N))
def addLeft (ι : Type) [Fintype ι] [DecidableEq ι] (p : BarLoop 𝕜 G κ N) :=
  writeLoop (join (const : Loops 𝕜 G (EFin G) ι N) (readLoop p))
def barSusp (p : BarLoop 𝕜 G ι N) := writeLoop (suspend (readLoop p))

omit [Fintype N] in
theorem suspend_congr [Center X] {p q : Loops 𝕜 G X ι N} (h : mark p = mark q) :
    mark (suspend p) = mark (suspend q) := by
  obtain ⟨H⟩ : GenLoop.Homotopic p q := Quotient.exact h
  let left : I × (I^(N ⊕ B 𝕜)) → I × (I^N) := fun z => (z.1,fun i => z.2 (.inl i))
  let right : I × (I^(N ⊕ B 𝕜)) → Euclid (B 𝕜) :=
    fun z => expand 1 (fun i => z.2 (.inr i))
  refine pi_eq (p := suspend p) (q := suspend q)
    (fun z => structureMap (H (left z)) (right z))
    (structure_cont (H.continuous.comp (by unfold left; fun_prop))
      (cont_expand continuous_const (by fun_prop))) ?_ ?_ ?_
  · intro x
    exact congrArg (fun y => structureMap y (right (0,x))) (H.apply_zero (fun i => x (.inl i)))
  · intro x
    exact congrArg (fun y => structureMap y (right (1,x))) (H.apply_one (fun i => x (.inl i)))
  · rintro t x ⟨i,hi⟩
    cases i with
    | inl i =>
      have he : H (left (t,x)) = origin _ _ _ _ :=
        (H.prop' t (fun k => x (.inl k)) ⟨i,hi⟩).trans (p.property _ ⟨i,hi⟩)
      rw [he,structure_origin]
    | inr i => exact structure_outer _ (expand_boundary zero_le_one ⟨i,hi⟩)

structure BarCocone (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (j : ℤ) (A : Type*) [AddCommGroup A] where
  value : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι], BarPi 𝕜 G ι (axis 𝕜 j (a+1)) → A
  mul : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p q : BarPi 𝕜 G ι (axis 𝕜 j (a+1))),
    value a (p*q) = value a p + value a q
  right : ∀ (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : BarLoop 𝕜 G ι (axis 𝕜 j (a+1))), value a (barMark (addRight κ p)) = value a (barMark p)
  left : ∀ (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : BarLoop 𝕜 G κ (axis 𝕜 j (a+1))), value a (barMark (addLeft ι p)) = value a (barMark p)
  susp : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : BarLoop 𝕜 G ι (axis 𝕜 j (a+1))),
    value (a+1) (barMark (barSusp p)) = value a (barMark p)

end Bost.Spec
