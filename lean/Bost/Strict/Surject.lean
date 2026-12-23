module

public import Bost.Strict.Forget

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

open scoped Classical
namespace Cyl

def hit (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) : Rule 𝕜 G j where
  claim := fun a {_} [_] [_] p => embed a (mark (p.row 0)) ∈ erase.range
  mono := by
    intro a ι _ _ p h
    exact ⟨level a (monoRow (h 0)),erase_level _ _⟩
  slide := by
    intro a ι _ _ p q h e
    rw [show mark (p.row 0) = mark (q.row 0) from Quotient.sound (h 0).1]
    exact e
  step := by
    intro a ι _ _ p q h e
    rw [← embed_susp a (p.row 0)]
    have he : mark (p.susp.row 0) = mark (q.row 0) := Quotient.sound (h 0).1
    exact (congrArg (fun x => embed (j := j) (a+1) x ∈ erase.range) he).mpr e

end Cyl

theorem erase_surjective :
    Function.Surjective (erase (𝕜 := 𝕜) (G := G) (j := j)) := by
  let H := (erase (𝕜 := 𝕜) (G := G) (j := j)).range
  have h : QuotientAddGroup.mk' H = 0 := by
    apply stable_ext
    intro a ι _ _ p
    exact (QuotientAddGroup.eq_zero_iff _).mpr ((Cyl.hit 𝕜 G j).run (a := a) (Cyl.flat p))
  intro x
  exact (QuotientAddGroup.eq_zero_iff (N := H) x).mp (DFunLike.congr_fun h x)

end Bost.Strict
