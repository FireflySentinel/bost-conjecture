import Bost.TopK.Structure
import Bost.Telescope.Smash

/-! # The homotopy groups of the idempotent spaces -/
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

/-- The homotopy group of the space of idempotents at level `a`. -/
abbrev Stage (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (A : Type*) [NormedRing A] (j : ℤ) (a : ℕ) :=
  Additive (HomotopyGroup (axis 𝕜 j (a+1)) (Proj A (Width 𝕜 a)) (reference A (Width 𝕜 a)))

def element (p : Family 𝕜 A j a) : Stage 𝕜 A j a := Additive.ofMul (Quotient.mk _ p)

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

/-- The homomorphism of homotopy groups given by the structure map. -/
def step (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    (A : Type*) [NormedRing A] [NormedAlgebra 𝕜 A] (j : ℤ) (a : ℕ) : Stage 𝕜 A j a →+ Stage 𝕜 A j (a+1) :=
  AddMonoidHom.mk'
    (fun x => Quotient.lift (fun p => element (advance p))
      (fun _ _ h => (element_eq _ _).mpr (advance_hom h)) x.toMul) (by
        intro x y
        obtain ⟨p,rfl⟩ := represents x
        obtain ⟨q,rfl⟩ := represents y
        let i := Classical.arbitrary (axis 𝕜 j (a+1))
        rw [← element_add i p q]
        change element (advance (transAt i p q)) = element (advance p) + element (advance q)
        rw [advance_trans]
        exact element_add (a:=a+1) (.inl i) (advance p) (advance q))

theorem step_element (p : Family 𝕜 A j a) : step 𝕜 A j a (element p) = element (advance p) := rfl

end Bost.TopK
