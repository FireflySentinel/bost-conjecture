module

public import Bost.Spec.Shift

@[expose] public section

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

section
variable (𝕜 G X)
def transition (j : ℤ) (a : ℕ) :
    ∀ b, a ≤ b → (Level 𝕜 G X j a →+ Level 𝕜 G X j b) :=
  fun _ h => Nat.leRec (motive := fun b _ => Level 𝕜 G X j a →+ Level 𝕜 G X j b)
    (AddMonoidHom.id _) (fun b _ f => (step j b).comp f) h

def StablePi (j : ℤ) := AddCommGroup.DirectLimit (Level 𝕜 G X j) (transition 𝕜 G X j)
instance (j : ℤ) : AddCommGroup (StablePi 𝕜 G X j) := by unfold StablePi; infer_instance
end

theorem transition_equiv (j : ℤ) (a b : ℕ) (h : a ≤ b) (x : Level 𝕜 G X j a) :
    levelEquiv j b (transition 𝕜 G X j a b h x) =
      bottTrans 𝕜 G X _ a b h (levelEquiv j a x) := by
  induction b,h using Nat.le_induction with
  | base =>
    rw [bottTrans_self]
    unfold transition
    rw [Nat.leRec_self]
    rfl
  | succ b h ih =>
    rw [bottTrans_succ 𝕜 G X _ a b h]
    have e : transition 𝕜 G X j a (b+1) (Nat.le.step h) =
        (step j b).comp (transition 𝕜 G X j a b h) := by
      unfold transition
      exact Nat.leRec_succ _ _ h
    rw [e,AddMonoidHom.comp_apply,step_equiv,ih,AddMonoidHom.comp_apply]

def comparison (j : ℤ) : StablePi 𝕜 G X j ≃+ KGeom 𝕜 G X j :=
  AddCommGroup.DirectLimit.congr (fun a => levelEquiv j a)
    (fun a b h => AddMonoidHom.ext fun x => transition_equiv j a b h x)

end Bost.Spec
