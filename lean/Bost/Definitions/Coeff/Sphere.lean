module

public import Definitions.Strict.Smash

@[expose] public section

noncomputable section

open scoped Classical

namespace Bost.Coeff

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {T : Type*} [MulAction G T] {o : T}

open Spec Matrix Strict

open scoped unitInterval

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open ContinuousMap

open scoped Topology.Homotopy

variable [TopologicalSpace T] [BottData 𝕜] {N : Type} [Fintype N] {j : ℤ}

section

open GenLoop

variable {U U' : Type*} [TopologicalSpace U] [TopologicalSpace U'] {u : U} {v : U'}
  [DecidableEq N] [Nonempty N]

def mkPi (p : Ω^ N U u) : HomotopyGroup N U u := Quotient.mk _ p

def onPiHom (N : Type) [DecidableEq N] [Nonempty N]
    (f : U → U') (hf : Continuous f) (e : f u = v) :
    HomotopyGroup N U u →* HomotopyGroup N U' v := by
  refine MonoidHom.mk' (onPi N f hf e) ?_
  intro p q
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      let i := Classical.arbitrary N
      have h : mkPi p * mkPi q = mkPi (transAt i q p) := HomotopyGroup.mul_spec (i := i)
      change onPi N f hf e (mkPi p * mkPi q) = mkPi (post f hf e p) * mkPi (post f hf e q)
      have h' : mkPi (post f hf e p) * mkPi (post f hf e q) =
          mkPi (transAt i (post f hf e q) (post f hf e p)) := HomotopyGroup.mul_spec (i := i)
      rw [h,h']
      change mkPi (post f hf e (transAt i q p)) = _
      apply congrArg mkPi
      apply GenLoop.ext
      intro x
      change f (transAt i q p x) = _
      simp only [transAt,GenLoop.coe_copy]
      split <;> rfl

end

end Bost.Coeff
