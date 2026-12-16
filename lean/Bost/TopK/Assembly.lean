import Bost.TopK.Terminal
import Bost.Telescope.Assembly

/-! # Assembly with values in the topological K-theory of the group algebra -/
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

omit [NeZero (BottData.d 𝕜)] in
theorem image_collapse (p : CubeAt 𝕜 G X j a) :
    image ((OrHom.collapse G X).loop p) = image p :=
  GenLoop.ext _ _ fun x => forget_to_point (p x)

theorem evaluate_collapse (x : Limit 𝕜 G X j) :
    evaluate 𝕜 G X j x =
      pointEquivalence (induced 𝕜 j (OrHom.collapse G X) x) := by
  obtain ⟨a,p,rfl⟩ := Telescope.represents x
  rw [induced_enter,pointEquivalence_enter,image_collapse,evaluate_enter]

/-- The Bost assembly map from the equivariant homology of the classifying space for proper actions to
the topological K-theory of `ℓ¹(G; 𝕜)`. It views a matrix over a transport groupoid as a matrix over
`ℓ¹(G; 𝕜)`. -/
def assembly (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    (G : Type*) [Group G] (j : ℤ) :
    Limit 𝕜 G (Proper.Simplex G) j →+ K 𝕜 (Ell1 G 𝕜) j :=
  evaluate 𝕜 G (Proper.Simplex G) j

theorem assembly_enter (p : CubeAt 𝕜 G (Proper.Simplex G) j a) :
    assembly 𝕜 G j (enter a p) = classOf (image p) := evaluate_enter p

theorem assembly_bijective_of_collapse (h : Function.Bijective (Telescope.assembly 𝕜 G j)) :
    Function.Bijective (assembly 𝕜 G j) := by
  rw [show ⇑(assembly 𝕜 G j) = pointEquivalence ∘ Telescope.assembly 𝕜 G j from
    funext fun x => evaluate_collapse x]
  exact pointEquivalence.bijective.comp h

variable [NeZero (BottData.c 𝕜)]

def toStable : K 𝕜 (Ell1 G 𝕜) j ≃+ StablePi 𝕜 G Pt j :=
  pointEquivalence.symm.trans Telescope.atPoint

theorem commutes (x : Limit 𝕜 G (Proper.Simplex G) j) :
    toStable (assembly 𝕜 G j x) = OrHom.assembly 𝕜 G j (Telescope.comparison x) := by
  change Telescope.atPoint (pointEquivalence.symm (evaluate 𝕜 G (Proper.Simplex G) j x)) = _
  rw [evaluate_collapse,AddEquiv.symm_apply_apply]
  exact Telescope.commutes x

end Bost.TopK
