module

public import Definitions.TopK.Groups

@[expose] public section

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

def transition (a : ℕ) : ∀ b, a ≤ b → (Stage 𝕜 A j a →+ Stage 𝕜 A j b) :=
  fun _ h => Nat.leRec (motive:=fun b _ => Stage 𝕜 A j a →+ Stage 𝕜 A j b)
    (AddMonoidHom.id _) (fun b _ f => (step 𝕜 A j b).comp f) h

abbrev K := AddCommGroup.DirectLimit (Stage 𝕜 A j) (transition 𝕜 A j)

end

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [NeZero (BottData.d 𝕜)]

def classOf {a : ℕ} (p : Family 𝕜 A j a) : K 𝕜 A j :=
  AddCommGroup.DirectLimit.of _ _ a (element p)

end Bost.TopK
