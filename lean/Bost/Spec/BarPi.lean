module

public import Bost.Spec.FlagPi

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

abbrev Realization (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] :=
  {x : Chain.SimplicialBar 𝕜 G (ι ⊕ ι) // DL.diag (DL.forget (Chain.simplicialHomeo x))}

def realizeEquiv : Realization 𝕜 G ι ≃ₜ Flagged 𝕜 G ι :=
  Chain.simplicialHomeo.subtype (fun _ => Iff.rfl)

def initial : Realization 𝕜 G ι := realizeEquiv.symm baseFlag
theorem realize_initial : realizeEquiv (initial (𝕜 := 𝕜) (G := G) (ι := ι)) = baseFlag :=
  realizeEquiv.apply_symm_apply _

abbrev BarLoop (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι]
    [DecidableEq ι] (N : Type) := Ω^ N (Realization 𝕜 G ι) initial

abbrev BarPi (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι]
    [DecidableEq ι] (N : Type) := HomotopyGroup N (Realization 𝕜 G ι) initial

def barMark (p : BarLoop 𝕜 G ι N) : BarPi 𝕜 G ι N := Quotient.mk _ p

def readLoop (p : BarLoop 𝕜 G ι N) :=
  dropFlag (post realizeEquiv realizeEquiv.continuous realize_initial p)

def writeLoop (p : Loops 𝕜 G (EFin G) ι N) : BarLoop 𝕜 G ι N :=
  post realizeEquiv.symm realizeEquiv.symm.continuous rfl (addFlag p)

def barEquiv : BarPi 𝕜 G ι N ≃ PiN 𝕜 G (EFin G) ι N :=
  Equiv.trans (show BarPi 𝕜 G ι N ≃ FlagPi 𝕜 G ι N from {
    toFun := onPi N realizeEquiv realizeEquiv.continuous realize_initial
    invFun := onPi N realizeEquiv.symm realizeEquiv.symm.continuous rfl
    left_inv := by
      intro v
      induction v using Quotient.inductionOn with
      | _ p =>
        apply congrArg (Quotient.mk _)
        exact GenLoop.ext _ _ fun x => realizeEquiv.symm_apply_apply (p x)
    right_inv := by
      intro v
      induction v using Quotient.inductionOn with
      | _ p =>
        apply congrArg (Quotient.mk _)
        exact GenLoop.ext _ _ fun x => realizeEquiv.apply_symm_apply (p x)
  }) flaggedEquiv

omit [Fintype N] in
theorem bar_read (p : BarLoop 𝕜 G ι N) : barEquiv (barMark p) = mark (readLoop p) := rfl
omit [Fintype N] in
theorem bar_write (p : Loops 𝕜 G (EFin G) ι N) : barEquiv.symm (mark p) = barMark (writeLoop p) := rfl

omit [Fintype N] in
theorem read_write (p : Loops 𝕜 G (EFin G) ι N) : mark (readLoop (writeLoop p)) = mark p :=
  barEquiv.apply_symm_apply (mark p)
omit [Fintype N] in
theorem write_read (p : BarLoop 𝕜 G ι N) : barMark (writeLoop (readLoop p)) = barMark p :=
  barEquiv.symm_apply_apply (barMark p)

end Bost.Spec
