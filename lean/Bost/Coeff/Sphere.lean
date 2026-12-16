import Bost.Coeff.Blocks
import Bost.Strict.Natural

/-! # The structure maps on the coefficient spaces -/
noncomputable section
open scoped Classical
namespace Bost.Coeff
open Ell1
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {T : Type*} [MulAction G T] {o : T}
open Spec Matrix Strict
open scoped unitInterval
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


open ContinuousMap 
open scoped Topology.Homotopy
variable [TopologicalSpace T] [BottData 𝕜] {N : Type} [Fintype N] {j : ℤ}

/-- The base point of the space of reduced idempotents. -/
def baseR (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] {T : Type*} [MulAction G T] [TopologicalSpace T] (o : T)
    (ι : Type) [Fintype ι] [DecidableEq ι] : Reduced 𝕜 G T ι := reduce (idle 𝕜 G ι o)

abbrev RLoop (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] {T : Type*} [MulAction G T]
    [TopologicalSpace T] (o : T) (ι : Type) [Fintype ι] [DecidableEq ι] (N : Type) :=
    Ω^ N (Reduced 𝕜 G T ι) (baseR 𝕜 G o ι)

abbrev RPi (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] {T : Type*} [MulAction G T]
    [TopologicalSpace T] (o : T) (ι : Type) [Fintype ι] [DecidableEq ι] (N : Type) :=
    HomotopyGroup N (Reduced 𝕜 G T ι) (baseR 𝕜 G o ι)

def cls (p : RLoop 𝕜 G o ι N) : RPi 𝕜 G o ι N := Quotient.mk _ p

omit [BottData 𝕜] in
theorem right_base : extendRR κ o (baseR 𝕜 G o ι) = baseR 𝕜 G o (ι ⊕ κ) :=
  base_eq (base_sum (Ell1 G 𝕜)) rfl

omit [BottData 𝕜] in
theorem left_base : extendLR κ o (baseR 𝕜 G o ι) = baseR 𝕜 G o (κ ⊕ ι) := by
  apply base_eq _ rfl
  exact congrArg (fun y => y.val.2) (block_base (𝕜:=𝕜) (G:=G) (X:=Pt) (ι:=κ) (κ:=ι))

theorem spin_base (v : Euclid (B 𝕜)) :
    spinR v (baseR 𝕜 G o ι) = baseR 𝕜 G o (Next 𝕜 ι) :=
  base_eq (conjugate_self (Cyc.bottMat_idem base_mul (coord 𝕜 v))) rfl

theorem spin_outer {v : Euclid (B 𝕜)} (hv : 1 ≤ ‖v‖) (x : Reduced 𝕜 G T ι) :
    spinR v x = baseR 𝕜 G o (Next 𝕜 ι) := by
  induction x using Quotient.inductionOn with
  | _ y => exact base_eq (tensor_outer y (v := v) (by linarith)) rfl

def right (κ : Type) [Fintype κ] [DecidableEq κ] (p : RLoop 𝕜 G o ι N) :
    RLoop 𝕜 G o (ι ⊕ κ) N := post (extendRR κ o) (extendRR_cont o) right_base p

def left (κ : Type) [Fintype κ] [DecidableEq κ] (p : RLoop 𝕜 G o ι N) :
    RLoop 𝕜 G o (κ ⊕ ι) N := post (extendLR κ o) (extendLR_cont o) left_base p

def susp (p : RLoop 𝕜 G o ι N) : RLoop 𝕜 G o (Next 𝕜 ι) (N ⊕ B 𝕜) :=
  smash (𝕜:=𝕜) (spinR (ι:=ι)) spinR_cont spin_base spin_outer p

section
open GenLoop
variable {U U' : Type*} [TopologicalSpace U] [TopologicalSpace U'] {u : U} {v : U'}
  [DecidableEq N] [Nonempty N]

def mkPi (p : Ω^ N U u) : HomotopyGroup N U u := Quotient.mk _ p

omit [Fintype N] in
theorem onPi_mul (f : U → U') (hf : Continuous f) (e : f u = v)
    (p q : HomotopyGroup N U u) :
    onPi N f hf e (p*q) = onPi N f hf e p * onPi N f hf e q := by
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
