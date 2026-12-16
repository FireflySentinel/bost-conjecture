import Bost.TopK.Groups

/-! # Periodic topological K-groups of a unital normed algebra -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}

open Telescope
section
variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    (A : Type*) [NormedRing A] [NormedAlgebra 𝕜 A] (j : ℤ)

/-- The composite of the structure maps from level `a` to level `b`. -/
def transition (a : ℕ) : ∀ b, a ≤ b → (Stage 𝕜 A j a →+ Stage 𝕜 A j b) :=
  fun _ h => Nat.leRec (motive:=fun b _ => Stage 𝕜 A j a →+ Stage 𝕜 A j b)
    (AddMonoidHom.id _) (fun b _ f => (step 𝕜 A j b).comp f) h

theorem identity (a : ℕ) : transition 𝕜 A j a a le_rfl = AddMonoidHom.id _ := by
  unfold transition
  rw [Nat.leRec_self]

theorem successor (a b : ℕ) (h : a ≤ b) :
    transition 𝕜 A j a (b+1) (Nat.le.step h) =
      (step 𝕜 A j b).comp (transition 𝕜 A j a b h) := by
  unfold transition
  exact Nat.leRec_succ _ _ h

instance directed :
    DirectedSystem (Stage 𝕜 A j) (fun a b h => transition 𝕜 A j a b h) where
  map_self := by intro a x; rw [identity]; rfl
  map_map := by
    intro k b a hab hbk x
    induction k,hbk using Nat.le_induction with
    | base => rw [identity]; rfl
    | succ k h ih =>
      rw [successor _ _ _ b k h,successor _ _ _ a k (hab.trans h),
        AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,ih]

/-- The topological K-group of `A` in degree `j`. It is the direct limit of the homotopy groups of the
spaces of idempotent matrices over `A` along multiplication by the Bott class. -/
abbrev K := AddCommGroup.DirectLimit (Stage 𝕜 A j) (transition 𝕜 A j)
end

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [NeZero (BottData.d 𝕜)]

def classOf {a : ℕ} (p : Family 𝕜 A j a) : K 𝕜 A j :=
  AddCommGroup.DirectLimit.of _ _ a (element p)

theorem exists_family (x : K 𝕜 A j) : ∃ a, ∃ p : Family 𝕜 A j a, x = classOf p := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih a y =>
    obtain ⟨p,rfl⟩ := represents y
    exact ⟨a,p,rfl⟩

theorem classOf_advance {a : ℕ} (p : Family 𝕜 A j a) :
    classOf (advance p) = classOf p := by
  have e : transition 𝕜 A j a (a+1) (Nat.le_succ a) = step 𝕜 A j a := by
    rw [successor 𝕜 A j a a le_rfl,identity,AddMonoidHom.comp_id]
  unfold classOf
  rw [← step_element,← e]
  exact AddCommGroup.DirectLimit.of_f _ _

end Bost.TopK
