module

public import Definitions.TopK.Blocks

public import Bost.TopK.Structure
public import Bost.Telescope.Tensor

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec Telescope
variable {ι κ α τ : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype τ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq τ]

section
variable {A : Type*} [Ring A]

theorem relabel_ref (e : ι ≃ κ) : relabel e (reference A ι) = reference A κ := by
  apply Subtype.ext
  apply Matrix.ext
  rintro (i|i) (k|k) <;>
    simp [relabel,reference,base,pair,Matrix.one_apply]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq α] in
theorem relabel_trans (e : ι ≃ κ) (f : κ ≃ α) (p : Proj A ι) :
    relabel f (relabel e p) = relabel (e.trans f) p := by
  apply Subtype.ext
  apply Matrix.ext
  rintro (i|i) (k|k) <;> rfl

omit [DecidableEq ι] in
theorem relabel_refl (p : Proj A ι) : relabel (Equiv.refl ι) p = p := by
  apply Subtype.ext
  apply Matrix.ext
  rintro (i|i) (k|k) <;> rfl

theorem blockSum_ref : blockSum (reference A ι) (reference A κ) = reference A (ι ⊕ κ) := by
  apply Subtype.ext
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;>
    simp [blockSum,reference,base,interleave,Matrix.one_apply]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq τ] in
theorem relabel_sum (e : ι ≃ κ) (f : α ≃ τ) (p : Proj A ι) (q : Proj A α) :
    relabel (Equiv.sumCongr e f) (blockSum p q) = blockSum (relabel e p) (relabel f q) := by
  apply Subtype.ext
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((k|k)|(k|k)) <;> rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem relabel_swap (p : Proj A ι) (q : Proj A κ) :
    relabel (Equiv.sumComm ι κ) (blockSum p q) = blockSum q p := by
  apply Subtype.ext
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((k|k)|(k|k)) <;> rfl

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq α] in
theorem relabel_assoc (p : Proj A ι) (q : Proj A κ) (r : Proj A α) :
    relabel (Equiv.sumAssoc ι κ α).symm (blockSum p (blockSum q r)) =
      blockSum (blockSum p q) r := by
  apply Subtype.ext
  apply Matrix.ext
  rintro (((i|i)|i)|((i|i)|i)) (((k|k)|k)|((k|k)|k)) <;> rfl

omit [DecidableEq ι] in
theorem relabel_empty (p : Proj A ι) (q : Proj A Empty) :
    relabel (Equiv.sumEmpty ι Empty) (blockSum p q) = p := by
  apply Subtype.ext
  apply Matrix.ext
  rintro (i|i) (k|k) <;> rfl

end

variable {A : Type*} [NormedRing A] {Z : Type*} [TopologicalSpace Z]

theorem pad_eq (p : Proj A ι) : pad p = blockSum p (reference A ι) := rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem continuous_relabel (e : ι ≃ κ) : Continuous (relabel (A:=A) e) :=
  (continuous_subtype_val.matrix_submatrix (pair e.symm) (pair e.symm)).subtype_mk _

omit [DecidableEq ι] [DecidableEq κ] in
theorem continuous_blockSum {p : Z → Proj A ι} {q : Z → Proj A κ}
    (hp : Continuous p) (hq : Continuous q) : Continuous fun z => blockSum (p z) (q z) :=
  ((hp.subtype_val.matrix_fromBlocks continuous_const continuous_const hq.subtype_val).matrix_submatrix
    (interleave ι κ) (interleave ι κ)).subtype_mk _

end Bost.TopK
