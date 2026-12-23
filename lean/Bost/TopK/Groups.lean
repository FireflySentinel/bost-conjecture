module

public import Definitions.TopK.Groups

public import Bost.TopK.Structure
public import Bost.Telescope.Smash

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

theorem advance_trans (i : axis 𝕜 j (a+1)) (p q : Family 𝕜 A j a) :
    advance (transAt i p q) =
      transAt (N:=axis 𝕜 j (a+2)) (Sum.inl i) (advance p) (advance q) := by
  refine (Strict.smash_trans (𝕜:=𝕜) structureMap continuous_structure
    structure_base structure_outer i p q).trans ?_
  exact congrArg (fun d : DecidableEq (axis 𝕜 j (a+1) ⊕ B 𝕜) =>
    @transAt _ _ _ _ d (Sum.inl i) (advance p) (advance q)) (Subsingleton.elim _ _)

omit [NormedAlgebra 𝕜 A] in
theorem represents (x : Stage 𝕜 A j a) : ∃ p, x = element p := by
  obtain ⟨p,h⟩ := Quotient.exists_rep x.toMul
  exact ⟨p,congrArg Additive.ofMul h.symm⟩

omit [NormedAlgebra 𝕜 A] in
theorem element_eq (p q : Family 𝕜 A j a) :
    element p = element q ↔ GenLoop.Homotopic p q :=
  ⟨fun h => Quotient.exact (congrArg Additive.toMul h),
    fun h => congrArg Additive.ofMul (Quotient.sound h)⟩

variable [NeZero (BottData.d 𝕜)]

omit [NormedAlgebra 𝕜 A] in
theorem element_add (i : axis 𝕜 j (a+1)) (p q : Family 𝕜 A j a) :
    element (transAt i p q) = element p + element q := by
  rw [add_comm (element p) (element q)]
  exact congrArg Additive.ofMul (HomotopyGroup.mul_spec (i:=i)).symm

theorem step_element (p : Family 𝕜 A j a) : step 𝕜 A j a (element p) = element (advance p) := rfl

end Bost.TopK
