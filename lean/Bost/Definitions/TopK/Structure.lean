module

public import Definitions.Telescope.Groups
public import Definitions.TopK.Product
public import Definitions.Strict.Smash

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

variable {A : Type*} [NormedRing A]

def pad (p : Proj A ι) : Proj A (ι ⊕ ι) := by
  refine ⟨(fromBlocks p.val 0 0 (base ι A)).submatrix (interleave ι ι) (interleave ι ι), ?_⟩
  rw [submatrix_mul_equiv]
  have h : base ι A * base ι A = base ι A := (reference A ι).property
  simp [fromBlocks_multiply,p.property,h]

def padMap : {f : C(Proj A ι, Proj A (ι ⊕ ι)) // f (reference A ι) = reference A (ι ⊕ ι)} := by
  have hContinuous : Continuous (pad (ι := ι) (A := A)) :=
    ((continuous_subtype_val.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_submatrix
      (interleave ι ι) (interleave ι ι)).subtype_mk _
  have hReference : pad (reference A ι) = reference A (ι ⊕ ι) := by
    apply Subtype.ext
    change (fromBlocks (base ι A) 0 0 (base ι A)).submatrix _ _ = base _ _
    unfold base
    rw [← fromBlocks_one (l := ι) (m := ι)]
    apply Matrix.ext
    rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl
  exact ⟨⟨pad, hContinuous⟩, hReference⟩

variable [NormedAlgebra 𝕜 A]

def structureMap (v : Euclid (B 𝕜)) (p : Proj A ι) : Proj A (Next 𝕜 ι ⊕ Next 𝕜 ι) :=
  pad (bott v p)

def structureMapData :
    { f : C(Euclid (B 𝕜) × Proj A ι, Proj A (Next 𝕜 ι ⊕ Next 𝕜 ι)) //
      (∀ v, f (v, reference A ι) = reference A _) ∧
      (∀ {v}, 1 ≤ ‖v‖ → ∀ p, f (v,p) = reference A _) } := by
  let f := bottMap (𝕜 := 𝕜) (ι := ι) (A := A)
  let g := padMap (ι := Next 𝕜 ι) (A := A)
  exact ⟨g.val.comp f.val, fun v => (congrArg g.val (f.property.1 v)).trans g.property,
    fun {v} hv p => (congrArg g.val (f.property.2 hv p)).trans g.property⟩

abbrev Family (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (A : Type*) [NormedRing A] (j : ℤ) (a : ℕ) :=
  Ω^ (axis 𝕜 j (a+1)) (Proj A (Width 𝕜 a)) (reference A (Width 𝕜 a))

def advance {a : ℕ} (p : Family 𝕜 A j a) : Family 𝕜 A j (a+1) :=
  Strict.smash (𝕜 := 𝕜) structureMap
    (by exact (structureMapData (𝕜 := 𝕜) (ι := Width 𝕜 a) (A := A)).val.continuous)
    (by exact (structureMapData (𝕜 := 𝕜) (ι := Width 𝕜 a) (A := A)).property.1)
    (by exact (structureMapData (𝕜 := 𝕜) (ι := Width 𝕜 a) (A := A)).property.2) p

end Bost.TopK
