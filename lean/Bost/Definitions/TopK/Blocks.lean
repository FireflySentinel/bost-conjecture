module

public import Definitions.TopK.Structure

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

def relabel (e : ι ≃ κ) (p : Proj A ι) : Proj A κ :=
  ⟨p.val.submatrix (pair e.symm) (pair e.symm),by rw [submatrix_mul_equiv,p.property]⟩

def blockSum (p : Proj A ι) (q : Proj A κ) : Proj A (ι ⊕ κ) :=
  ⟨(fromBlocks p.val 0 0 q.val).submatrix (interleave ι κ) (interleave ι κ),by
    rw [submatrix_mul_equiv]
    simp [fromBlocks_multiply,p.property,q.property]⟩

end

variable {A : Type*} [NormedRing A]

def relabelMap (e : ι ≃ κ) :
    {f : C(Proj A ι, Proj A κ) // f (reference A ι) = reference A κ} := by
  refine ⟨⟨relabel e, (continuous_subtype_val.matrix_submatrix (pair e.symm) (pair e.symm)).subtype_mk _⟩, ?_⟩
  change relabel e (reference A ι) = reference A κ
  apply Subtype.ext
  apply Matrix.ext
  rintro (i|i) (k|k) <;>
    simp [relabel,reference,base,pair,Matrix.one_apply]

def blockSumMap :
    {f : C(Proj A ι × Proj A κ, Proj A (ι ⊕ κ)) //
      f (reference A ι, reference A κ) = reference A (ι ⊕ κ)} := by
  refine ⟨⟨fun z => blockSum z.1 z.2, ?_⟩, ?_⟩
  · exact ((continuous_fst.subtype_val.matrix_fromBlocks continuous_const continuous_const
      continuous_snd.subtype_val).matrix_submatrix (interleave ι κ) (interleave ι κ)).subtype_mk _
  · apply Subtype.ext
    apply Matrix.ext
    rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;>
      simp [blockSum,reference,base,interleave,Matrix.one_apply]

end Bost.TopK
