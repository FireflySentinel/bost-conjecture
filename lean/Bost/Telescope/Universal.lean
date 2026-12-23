module

public import Bost.Telescope.Compatible
public import Bost.OrHom.Colimit

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]
open GenLoop
variable {A : Type*} [AddCommGroup A]

variable [NeZero (BottData.c 𝕜)]

namespace SeqCone
variable (c : SeqCone 𝕜 G X j A)

def onPi (a : ℕ) (p : OrbitPi 𝕜 G X ι (axis 𝕜 j (a+1))) : A :=
  Quotient.lift (c.read a) (fun _ _ h => c.read_hom a h) p

theorem read_mul (a : ℕ) (p q : OrbitPi 𝕜 G X ι (axis 𝕜 j (a+1))) :
    c.onPi a (p*q) = c.onPi a p + c.onPi a q := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      let i := Classical.arbitrary (axis 𝕜 j (a+1))
      change c.onPi a (cls p * cls q) = c.read a p + c.read a q
      rw [show cls p * cls q = cls (transAt i q p) from HomotopyGroup.mul_spec (i:=i)]
      exact (c.read_join a i q p).trans (add_comm _ _)

def extend : OrHom.Cone 𝕜 G X j A where
  value := fun a {_} [_] [_] p => c.onPi a p
  mul := fun a {_} [_] [_] p q => c.read_mul a p q
  padR := fun a {_ κ} [_] [_] [_] [_] p => (c.read_expand a (Expands.right_block (κ:=κ) p)).symm
  padL := fun a {_ κ} [_] [_] [_] [_] p => (c.read_expand a (Expands.left_block (κ:=κ) p)).symm
  bott := fun a {_} [_] [_] p => c.read_step a p

def lift : H 𝕜 G X j →+ A := c.extend.lift

theorem lift_level (a : ℕ) (p : CubeAt 𝕜 G X j a) :
    c.lift (level a (cls p)) = c.value a p :=
  (c.extend.lift_level a (cls p)).trans (c.read_value a p)

end SeqCone

theorem ext {f g : H 𝕜 G X j →+ A}
    (h : ∀ (a : ℕ) (p : CubeAt 𝕜 G X j a), f (level a (cls p)) = g (level a (cls p))) :
    f = g := by
  apply hom_ext_loop
  intro a ι _ _ p
  suffices ∀ (k : ℕ), Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a) →
      f (level a (cls p)) = g (level a (cls p)) from
    this _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 a)))
  intro k hk
  induction k generalizing a ι with
  | zero =>
    have hp : Fintype.card ι ≤ Fintype.card (Width 𝕜 a) := by simpa using hk
    have he := h a (place (fit hp) p)
    unfold place relabel at he
    rwa [level_rename,level_right] at he
  | succ k ih =>
    rw [← level_susp a p]
    exact ih (a+1) (susp p) (bound_step hk)

theorem isColimit (c : SeqCone 𝕜 G X j A) :
    ∃! f : H 𝕜 G X j →+ A, ∀ (a : ℕ) (p : CubeAt 𝕜 G X j a),
      f (level a (cls p)) = c.value a p :=
  ⟨c.lift,c.lift_level,fun _ h => ext fun a p => (h a p).trans (c.lift_level a p).symm⟩

end Bost.Telescope
