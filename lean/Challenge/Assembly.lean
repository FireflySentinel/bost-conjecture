import Challenge.KTheory

/-! # The assembly map -/

/-! ### `Bost/TopK/Evaluation.lean` -/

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

end Bost.TopK

end

/-! ### `Bost/TopK/Assembly.lean` -/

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
variable [NeZero (BottData.d 𝕜)]

/-- The Bost assembly map from the equivariant homology of the classifying space for proper actions to
the topological K-theory of `ℓ¹(G; 𝕜)`. It views a matrix over a transport groupoid as a matrix over
`ℓ¹(G; 𝕜)`. -/
def assembly (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    (G : Type*) [Group G] (j : ℤ) :
    Limit 𝕜 G (Proper.Simplex G) j →+ K 𝕜 (Ell1 G 𝕜) j :=
  evaluate 𝕜 G (Proper.Simplex G) j

end Bost.TopK

end
