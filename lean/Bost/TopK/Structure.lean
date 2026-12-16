import Bost.TopK.Product
import Bost.Strict.Smash
import Bost.Telescope.Groups

/-! # The structure maps for topological K-theory of a normed algebra -/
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

/-- Block sum with a reference projection of the same size. -/
def pad (p : Proj A ι) : Proj A (ι ⊕ ι) :=
  ⟨(fromBlocks p.val 0 0 (base ι A)).submatrix (interleave ι ι) (interleave ι ι),by
    rw [submatrix_mul_equiv]
    have h : base ι A * base ι A = base ι A := (reference A ι).property
    simp [fromBlocks_multiply,p.property,h]⟩

theorem pad_ref : pad (reference A ι) = reference A (ι ⊕ ι) := by
  apply Subtype.ext
  change (fromBlocks (base ι A) 0 0 (base ι A)).submatrix _ _ = base (ι ⊕ ι) _
  unfold base
  rw [← fromBlocks_one (l:=ι) (m:=ι)]
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

theorem continuous_pad : Continuous (pad (ι:=ι) (A:=A)) :=
  ((continuous_subtype_val.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_submatrix
    (interleave ι ι) (interleave ι ι)).subtype_mk _

variable [NormedAlgebra 𝕜 A]

/-- The product with the Bott class, followed by a reference block of the same size. -/
def structureMap (v : Euclid (B 𝕜)) (p : Proj A ι) : Proj A (Next 𝕜 ι ⊕ Next 𝕜 ι) :=
  pad (bott v p)

theorem structure_base (v : Euclid (B 𝕜)) :
    structureMap v (reference A ι) = reference A _ := by
  rw [structureMap,bott_ref,pad_ref]

theorem structure_outer {v : Euclid (B 𝕜)} (h : 1 ≤ ‖v‖) (p : Proj A ι) :
    structureMap v p = reference A _ := by rw [structureMap,bott_outer h,pad_ref]

theorem continuous_structure :
    Continuous fun z : Euclid (B 𝕜) × Proj A ι => structureMap z.1 z.2 :=
  continuous_pad.comp (continuous_bott continuous_snd continuous_fst)

/-- The loops of idempotents at level `a`. -/
abbrev Family (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (A : Type*) [NormedRing A] (j : ℤ) (a : ℕ) :=
  Ω^ (axis 𝕜 j (a+1)) (Proj A (Width 𝕜 a)) (reference A (Width 𝕜 a))

/-- The structure map from level `a` to level `a + 1`. -/
def advance {a : ℕ} (p : Family 𝕜 A j a) : Family 𝕜 A j (a+1) :=
  Strict.smash (𝕜:=𝕜) structureMap continuous_structure structure_base structure_outer p

theorem advance_hom {a : ℕ} {p q : Family 𝕜 A j a} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (advance p) (advance q) :=
  Strict.smash_hom (𝕜:=𝕜) structureMap continuous_structure structure_base structure_outer h

end Bost.TopK
