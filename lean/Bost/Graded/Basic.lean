module

public import Bost.Ell1

@[expose] public section

noncomputable section

namespace Bost

variable (G R : Type*) [Group G] [NormedRing R] [NormedAlgebra ℝ R]

structure ClosedGrading where
  piece : G → Submodule ℝ R
  isClosed_piece : ∀ g, IsClosed (piece g : Set R)
  one_mem : (1 : R) ∈ piece 1
  mul_mem : ∀ {g h : G} {x y : R}, x ∈ piece g → y ∈ piece h → x * y ∈ piece (g * h)

namespace ClosedGrading

variable {G R} (D : ClosedGrading G R)

theorem tsum_mem_piece {ι : Type*} {g : G} {f : ι → R} (hf : ∀ i, f i ∈ D.piece g) :
    (∑' i, f i) ∈ D.piece g := by
  by_cases hs : Summable f
  · exact (D.isClosed_piece g).mem_of_tendsto hs.hasSum
      (Filter.Eventually.of_forall fun s => (D.piece g).sum_mem fun i _ => hf i)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact (D.piece g).zero_mem

theorem list_prod_mem {p : G → R} (hp : ∀ g, p g ∈ D.piece g) (l : List G) :
    (l.map p).prod ∈ D.piece l.prod := by
  induction l with
  | nil => exact D.one_mem
  | cons g l ih => exact D.mul_mem (hp g) ih

variable [CompleteSpace R]

def diagonal : Subalgebra ℝ (Ell1 G R) where
  carrier := {x | ∀ g, x g ∈ D.piece g}
  mul_mem' := by
    intro x y hx hy g
    rw [Ell1.mul_apply]
    exact D.tsum_mem_piece fun h => by
      simpa only [mul_inv_cancel_left] using D.mul_mem (hx h) (hy (h⁻¹ * g))
  add_mem' := fun hx hy g => (D.piece g).add_mem (hx g) (hy g)
  algebraMap_mem' := by
    intro r g
    classical
    rw [Ell1.algebraMap_eq_single, Ell1.single_apply]
    split_ifs with hg
    · subst g
      rw [Algebra.algebraMap_eq_smul_one]
      exact (D.piece 1).smul_mem r D.one_mem
    · exact (D.piece g).zero_mem

@[simp] theorem mem_diagonal {x : Ell1 G R} : x ∈ D.diagonal ↔ ∀ g, x g ∈ D.piece g := Iff.rfl

theorem isClosed_diagonal : IsClosed (D.diagonal : Set (Ell1 G R)) := by
  change IsClosed {x : Ell1 G R | ∀ g, x g ∈ D.piece g}
  rw [show {x : Ell1 G R | ∀ g, x g ∈ D.piece g} =
      ⋂ g, (fun x : Ell1 G R => x g) ⁻¹' (D.piece g : Set R) by ext x; simp]
  exact isClosed_iInter fun g => (D.isClosed_piece g).preimage (Ell1.continuous_eval g)

instance : CompleteSpace D.diagonal := D.isClosed_diagonal.completeSpace_coe

open scoped Matrix.Norms.Operator in
def matrix (ι : Type*) [Fintype ι] [DecidableEq ι] : ClosedGrading G (Matrix ι ι R) where
  piece g :=
    { carrier := {A | ∀ i j, A i j ∈ D.piece g}
      zero_mem' := fun _ _ => (D.piece g).zero_mem
      add_mem' := fun hA hB i j => (D.piece g).add_mem (hA i j) (hB i j)
      smul_mem' := fun r _ hA i j => (D.piece g).smul_mem r (hA i j) }
  isClosed_piece g := by
    change IsClosed {A : Matrix ι ι R | ∀ i j, A i j ∈ D.piece g}
    rw [show {A : Matrix ι ι R | ∀ i j, A i j ∈ D.piece g} =
        ⋂ (i : ι) (j : ι), (fun A : Matrix ι ι R => A i j) ⁻¹' (D.piece g : Set R) by
      ext A; simp]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      (D.isClosed_piece g).preimage (continuous_id.matrix_elem i j)
  one_mem := by
    intro i j
    change (1 : Matrix ι ι R) i j ∈ D.piece 1
    by_cases h : i = j
    · subst j
      simpa only [Matrix.one_apply_eq] using D.one_mem
    · rw [Matrix.one_apply_ne (α := R) h]
      exact (D.piece 1).zero_mem
  mul_mem := by
    intro g h A B hA hB i j
    rw [Matrix.mul_apply]
    exact (D.piece (g * h)).sum_mem fun k _ => D.mul_mem (hA i k) (hB k j)

end ClosedGrading

end Bost
