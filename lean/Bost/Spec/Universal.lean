import Bost.Spec.Assembly
import Bost.Spec.Cocone
open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

open Cyc
variable [Center X] [BottData 𝕜]

open scoped Classical

instance (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) (a : ℕ) :
    Nonempty (axis 𝕜 j (a+1)) := ⟨(Sum.inr (Sum.inr ()) : axis 𝕜 j a ⊕ B 𝕜)⟩

/-- Compatible maps out of the positive-dimensional homotopy groups.
The maps in the diagram are the two block inclusions and Bott suspension. -/
structure SpectrumCocone (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Center X]
    (j : ℤ) (A : Type*) [AddCommGroup A] where
  atLevel : ∀ a, Cocone 𝕜 G X (axis 𝕜 j (a+1)) A
  susp : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : Loops 𝕜 G X ι (axis 𝕜 j (a+1))),
    (atLevel (a+1)).value (mark (suspend p)) = (atLevel a).value (mark p)

theorem incl_step {j : ℤ} (a : ℕ) (x : Level 𝕜 G X j a) :
    incl (a+1) (step j a x) = incl a x := by
  have e : transition 𝕜 G X j a (a+1) (Nat.le_succ a) = step j a := by
    unfold transition
    rw [Nat.leRec_succ _ _ le_rfl,Nat.leRec_self,AddMonoidHom.comp_id]
  rw [← e]
  exact AddCommGroup.DirectLimit.of_f _ _

namespace SpectrumCocone
variable {j : ℤ} {A : Type*} [AddCommGroup A] (c : SpectrumCocone 𝕜 G X j A)

def raise (a : ℕ) : Level 𝕜 G X j a →+ A :=
  (c.atLevel a).lift.comp (step j a)

theorem next (a : ℕ) :
    (c.atLevel (a+1)).lift.comp (step j (a+1)) = (c.atLevel a).lift := by
  apply Stage.hom_ext_loop
  intro ι _ _ p
  change (c.atLevel (a+1)).lift (Stage.shift (Stage.ofLoop p).cls) = _
  rw [Stage.shift_loop]
  exact ((c.atLevel (a+1)).lift_apply (mark (suspend p))).trans
    ((c.susp a p).trans ((c.atLevel a).lift_apply (mark p)).symm)

theorem raise_trans (a b : ℕ) (h : a ≤ b) (x : Level 𝕜 G X j a) :
    c.raise b (transition 𝕜 G X j a b h x) = c.raise a x := by
  induction b,h using Nat.le_induction with
  | base =>
    unfold transition
    rw [Nat.leRec_self]
    rfl
  | succ b h ih =>
    have e : transition 𝕜 G X j a (b+1) (Nat.le.step h) =
        (step j b).comp (transition 𝕜 G X j a b h) := by
      unfold transition
      exact Nat.leRec_succ _ _ h
    rw [e,raise,c.next]
    exact ih

def lift : StablePi 𝕜 G X j →+ A :=
  AddCommGroup.DirectLimit.lift _ _ _ c.raise c.raise_trans

theorem lift_incl (a : ℕ) (x : Level 𝕜 G X j a) :
    c.lift (incl a x) = c.raise a x := AddCommGroup.DirectLimit.lift_of _ _ _ _ _

theorem lift_apply (a : ℕ) (p : PiN 𝕜 G X ι (axis 𝕜 j (a+1))) :
    c.lift (incl (a+1) (includePi p)) = (c.atLevel a).value p := by
  rw [lift_incl,raise,c.next]
  exact (c.atLevel a).lift_apply p

theorem unique (f : StablePi 𝕜 G X j →+ A)
    (h : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (p : PiN 𝕜 G X ι (axis 𝕜 j (a+1))),
      f (incl (a+1) (includePi p)) = (c.atLevel a).value p) : f = c.lift := by
  apply AddCommGroup.DirectLimit.hom_ext
  intro a
  have he : f.comp (incl (a+1)) = (c.atLevel a).lift :=
    (c.atLevel a).unique _ (h a)
  apply AddMonoidHom.ext
  intro x
  change f (incl a x) = c.lift (incl a x)
  rw [lift_incl,← incl_step a x]
  exact DFunLike.congr_fun he (step j a x)

end SpectrumCocone
end Bost.Spec
