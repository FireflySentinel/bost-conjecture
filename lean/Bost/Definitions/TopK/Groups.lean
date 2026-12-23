module

public import Definitions.TopK.Structure

@[expose] public section

noncomputable section

open scoped Classical unitInterval Topology Topology.Homotopy

open ContinuousMap

namespace Bost.TopK

open Matrix Spec

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}

open Telescope GenLoop

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] {a : ℕ}

abbrev Stage (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (A : Type*) [NormedRing A] (j : ℤ) (a : ℕ) :=
  Additive (HomotopyGroup (axis 𝕜 j (a+1)) (Proj A (Width 𝕜 a)) (reference A (Width 𝕜 a)))

def element (p : Family 𝕜 A j a) : Stage 𝕜 A j a := Additive.ofMul (Quotient.mk _ p)

def step (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    (A : Type*) [NormedRing A] [NormedAlgebra 𝕜 A] (j : ℤ) (a : ℕ) : Stage 𝕜 A j a →+ Stage 𝕜 A j (a+1) :=
  AddMonoidHom.mk'
    (fun x => Quotient.lift (fun p => element (advance p))
      (fun _ _ h => by
        obtain ⟨H⟩ := h
        exact congrArg Additive.ofMul (Quotient.sound ⟨Strict.smashHomotopy (𝕜 := 𝕜) structureMap
          (structureMapData (𝕜 := 𝕜) (ι := Width 𝕜 a) (A := A)).val.continuous
          (structureMapData (𝕜 := 𝕜) (ι := Width 𝕜 a) (A := A)).property.1
          (structureMapData (𝕜 := 𝕜) (ι := Width 𝕜 a) (A := A)).property.2 H⟩)) x.toMul) (by
        intro x y
        let : DecidableEq (axis 𝕜 j (a+1) ⊕ B 𝕜) := fun x y => Classical.propDecidable (x = y)
        exact congrArg Additive.ofMul ((Strict.smashPiHom (𝕜 := 𝕜) (N := axis 𝕜 j (a+1)) structureMap
          (structureMapData (𝕜 := 𝕜) (ι := Width 𝕜 a) (A := A)).val.continuous
          (structureMapData (𝕜 := 𝕜) (ι := Width 𝕜 a) (A := A)).property.1
          (structureMapData (𝕜 := 𝕜) (ι := Width 𝕜 a) (A := A)).property.2).map_mul x.toMul y.toMul))

end Bost.TopK
