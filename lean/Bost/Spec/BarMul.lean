module

public import Bost.Spec.BarPi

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

open GenLoop
variable [DecidableEq N] [Nonempty N]

omit [Fintype N] in
theorem bar_mul (p q : BarPi 𝕜 G ι N) :
    barEquiv (p*q) = barEquiv p * barEquiv q := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      let i := Classical.arbitrary N
      change barEquiv (barMark p * barMark q) = mark (readLoop p) * mark (readLoop q)
      have h : barMark p * barMark q = barMark (transAt i q p) :=
        HomotopyGroup.mul_spec (i := i)
      rw [h,bar_read,← mark_trans i]
      apply congrArg mark
      apply GenLoop.ext
      intro x
      change projection (realizeEquiv (transAt i q p x)) = _
      simp only [transAt,GenLoop.coe_copy]
      split <;> rfl

omit [Fintype N] in
theorem bar_symm_mul (p q : PiN 𝕜 G (EFin G) ι N) :
    barEquiv.symm (p*q) = barEquiv.symm p * barEquiv.symm q := by
  apply barEquiv.injective
  rw [bar_mul,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end Bost.Spec
