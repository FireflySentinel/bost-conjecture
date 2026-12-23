module

public import Bost.Strict.Smash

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

theorem shiftC_unit (v : Euclid (B 𝕜)) :
    shiftC v (unitC (𝕜 := 𝕜) (G := G) (ι := ι)) = unitC := by
  rw [unitC,shiftC_pack]
  exact congrArg pack (Subtype.ext (structure_origin v))

theorem shiftC_outer {v : Euclid (B 𝕜)} (h : 1 ≤ ‖v‖) (x : Coend 𝕜 G (EFin G) ι) :
    shiftC v x = unitC :=
  congrArg pack (Subtype.ext (structure_outer (rep x).val h))

def suspC (p : CLoop 𝕜 G ι N) : CLoop 𝕜 G (Next 𝕜 ι) (N ⊕ B 𝕜) :=
  smash (𝕜 := 𝕜) (shiftC (ι := ι)) shiftC_cont shiftC_unit shiftC_outer p

omit [Fintype N] in
theorem suspC_hom {p q : CLoop 𝕜 G ι N} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (suspC p) (suspC q) :=
  smash_hom (𝕜 := 𝕜) (shiftC (ι := ι)) shiftC_cont shiftC_unit shiftC_outer h

omit [Fintype N] in
theorem suspC_compress (p : SLoop 𝕜 G ι N) : suspC (compress p) = compress (suspS p) :=
  GenLoop.ext _ _ fun _ => shiftC_pack _ _

theorem inC_susp (a : ℕ) (p : CLoop 𝕜 G ι (axis 𝕜 j (a+1))) :
    inC (j := j) (a+1) (cmark (suspC p)) = inC a (cmark p) := by
  have h : cmark (suspC p) = cmark (suspC (compress (liftC p))) :=
    Quotient.sound (suspC_hom (compress_lift p))
  have e := h.trans (congrArg cmark (suspC_compress (liftC p)))
  exact (congrArg (inC (j := j) (a+1)) e).trans
    ((level_susp a (liftC p)).trans (inC_loop a p).symm)

end Bost.Strict
