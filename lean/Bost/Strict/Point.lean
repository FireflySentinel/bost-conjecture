module

public import Bost.Strict.Compare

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

def point (x : Coend 𝕜 G (EFin G) ι) : Idems 𝕜 G Pt ι := Spec.forget (rep x).val

omit [BottData 𝕜] in
theorem point_mk (a : Raw 𝕜 G (EFin G) ι) :
    (point (Quot.mk _ a)).val.2 = matrix a.2.2 := read_mk a

omit [BottData 𝕜] in
theorem point_cont : Continuous (point (𝕜 := 𝕜) (G := G) (ι := ι)) :=
  (continuous_const.prodMk cont_read.subtype_val).subtype_mk _

omit [BottData 𝕜] in
theorem point_unit : point (unitC (𝕜 := 𝕜) (G := G) (ι := ι)) = origin _ _ _ _ :=
  Subtype.ext (Prod.ext rfl read_unit)

def collapseC (p : CLoop 𝕜 G ι N) : Loops 𝕜 G Pt ι N := post point point_cont point_unit p

omit [Fintype N] [BottData 𝕜] in
theorem collapse_compress (p : SLoop 𝕜 G ι N) : collapseC (compress p) = collapse (dropS p) :=
  GenLoop.ext _ _ fun x => Subtype.ext (Prod.ext rfl (rep_equal (p x)).1)

def inC (a : ℕ) (x : CPi 𝕜 G ι (axis 𝕜 j (a+1))) : GroupAt 𝕜 G j :=
  QuotientAddGroup.mk (FreeAbelianGroup.of (⟨a,ι,x⟩ : Node 𝕜 G j))

theorem inC_pack (a : ℕ) (p : SPi 𝕜 G ι (axis 𝕜 j (a+1))) :
    inC a (packPi p) = inS a p := rfl

theorem inC_loop (a : ℕ) (p : CLoop 𝕜 G ι (axis 𝕜 j (a+1))) :
    inC a (cmark p) = level a (liftC p) := by
  rw [level,← inC_pack]
  exact congrArg (inC a) (Quotient.sound (compress_lift p))

def assembly (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) :
    GroupAt 𝕜 G j →+ StablePi 𝕜 G Pt j := (Spec.assembly 𝕜 G j).comp erase

theorem assembly_loop (a : ℕ) (p : CLoop 𝕜 G ι (axis 𝕜 j (a+1))) :
    assembly 𝕜 G j (inC a (cmark p)) = incl (a+1) (Stage.ofLoop (collapseC p)).cls := by
  rw [inC_loop,assembly,AddMonoidHom.comp_apply,erase_level]
  refine (Spec.assembly_loop (j := j) (a+1) (dropS (liftC p))).trans ?_
  rw [← collapse_compress]
  have h : mark (collapseC (compress (liftC p))) = mark (collapseC p) :=
    Quotient.sound (post_congr point point_cont point_unit (compress_lift p).symm)
  exact congrArg (fun x => incl (j := j) (a+1) (includePi x)) h

end Bost.Strict
