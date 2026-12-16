import Bost.TopK.Forget

/-! # Evaluation of the coefficient diagram on the idempotents of the group algebra -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}

open Strict OrHom Telescope
variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {a : ℕ}

/-- The map of homotopy groups at level `a` induced by forgetting the labels. -/
def forgetAt (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [Nonempty X] (j : ℤ) (a : ℕ) :
    Telescope.GroupAt 𝕜 G X j a →+ Stage 𝕜 (Ell1 G 𝕜) j a :=
  AddMonoidHom.mk' (fun p => Additive.ofMul (onPi _ forget continuous_forget forget_unit p.toMul))
    (fun p q => congrArg Additive.ofMul
      (Coeff.onPi_mul forget continuous_forget forget_unit p.toMul q.toMul))

theorem forgetAt_element (p : CubeAt 𝕜 G X j a) :
    forgetAt 𝕜 G X j a (Telescope.element a p) = element (image p) := rfl

theorem image_cell {O : Orbit G} (p : CubeAt 𝕜 G X j a) (x : axis 𝕜 j (a+1) → I)
    (v : Weight O X) (q : Reduced 𝕜 G O.T (Width 𝕜 a)) (hx : p x = cell v q) :
    (image p x).val = matrix q := by
  change (forget (p x)).val = _
  rw [hx,forget_cell]

variable [NeZero (BottData.d 𝕜)]

theorem forgetAt_step (x : Telescope.GroupAt 𝕜 G X j a) :
    forgetAt 𝕜 G X j (a+1) (Telescope.step 𝕜 G X j a x) =
      step 𝕜 (Ell1 G 𝕜) j a (forgetAt 𝕜 G X j a x) := by
  obtain ⟨p,rfl⟩ := element_surj a x
  rw [Telescope.step_element,forgetAt_element,forgetAt_element,step_element,image_advance]

theorem forgetAt_transition (a b : ℕ) (h : a ≤ b) (x : Telescope.GroupAt 𝕜 G X j a) :
    forgetAt 𝕜 G X j b (Telescope.transition 𝕜 G X j a b h x) =
      transition 𝕜 (Ell1 G 𝕜) j a b h (forgetAt 𝕜 G X j a x) := by
  induction b,h using Nat.le_induction with
  | base => rw [Telescope.identity,identity]; rfl
  | succ b h ih =>
    rw [Telescope.successor _ _ _ _ a b h,successor _ _ _ a b h,AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply,forgetAt_step,ih]

/-- The homomorphism induced by the projection of `X` to a point. It forgets the labels and keeps the
matrix over `ℓ¹(G; 𝕜)`. -/
def evaluate (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X] [Nonempty X] (j : ℤ) :
    Limit 𝕜 G X j →+ K 𝕜 (Ell1 G 𝕜) j :=
  AddCommGroup.DirectLimit.map (forgetAt 𝕜 G X j)
    (fun a b h => AddMonoidHom.ext (forgetAt_transition a b h))

theorem evaluate_enter (p : CubeAt 𝕜 G X j a) :
    evaluate 𝕜 G X j (enter a p) = classOf (image p) := by
  unfold evaluate enter includeAt classOf
  rw [AddCommGroup.DirectLimit.map_apply_of,forgetAt_element]

end Bost.TopK
