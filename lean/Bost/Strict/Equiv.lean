module

public import Bost.Strict.Blend

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc

open scoped Matrix.Norms.Operator

open ContinuousMap
open scoped Topology.Homotopy

variable {N : Type} [Fintype N]
abbrev SLoop (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι]
    [DecidableEq ι] (N : Type) := Ω^ N (SingleSpace 𝕜 G ι) unitS
abbrev CLoop (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι]
    [DecidableEq ι] (N : Type) := Ω^ N (Coend 𝕜 G (EFin G) ι) unitC
abbrev SPi (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι]
    [DecidableEq ι] (N : Type) := HomotopyGroup N (SingleSpace 𝕜 G ι) unitS
abbrev CPi (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι]
    [DecidableEq ι] (N : Type) := HomotopyGroup N (Coend 𝕜 G (EFin G) ι) unitC

def compress (p : SLoop 𝕜 G ι N) : CLoop 𝕜 G ι N := post pack cont_pack rfl p
def liftC (p : CLoop 𝕜 G ι N) : SLoop 𝕜 G ι N := post restore cont_restore restore_unit p

omit [Fintype N] in
theorem compress_lift (p : CLoop 𝕜 G ι N) : GenLoop.Homotopic p (compress (liftC p)) := by
  refine post_hom (fun z => deform z.1 (p z.2))
    (cont_deform.comp (continuous_fst.prodMk (p.val.continuous.comp continuous_snd)))
    (fun _ => deform_zero _) (fun _ => deform_one _) ?_
  intro t x hx
  rw [show p x = unitC from p.property x hx,deform_unit]

omit [Fintype N] in
theorem lift_compress (p : SLoop 𝕜 G ι N) : GenLoop.Homotopic p (liftC (compress p)) := by
  let q := post (tune 1) (cont_tune.comp (continuous_const.prodMk continuous_id)) (tune_unit 1) p
  have h : GenLoop.Homotopic p q := by
    refine post_hom (fun z => tune z.1 (p z.2))
      (cont_tune.comp (continuous_fst.prodMk (p.val.continuous.comp continuous_snd)))
      (fun _ => tune_zero _) (fun _ => rfl) ?_
    intro t x hx
    rw [show p x = unitS from p.property x hx,tune_unit]
  apply h.trans
  refine post_hom (fun z => merge z.1 (p z.2))
    (cont_merge.comp (continuous_fst.prodMk (p.val.continuous.comp continuous_snd)))
    (fun _ => merge_zero _) (fun _ => merge_one _) ?_
  intro t x hx
  rw [show p x = unitS from p.property x hx,merge_unit]

def packPi : SPi 𝕜 G ι N ≃ CPi 𝕜 G ι N where
  toFun := onPi N pack cont_pack rfl
  invFun := onPi N restore cont_restore restore_unit
  left_inv x := Quotient.inductionOn x fun p => Quotient.sound (lift_compress p).symm
  right_inv x := Quotient.inductionOn x fun p => Quotient.sound (compress_lift p).symm

end Bost.Strict
