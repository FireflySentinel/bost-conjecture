module

public import Bost.Graded.Basic
public import Bost.WordCont
public import Bost.IdemFix

@[expose] public section

noncomputable section

namespace Bost

variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

namespace ClosedGrading

variable (D : ClosedGrading G R)

theorem single_mem_diagonal (g : G) {r : R} (hr : r ∈ D.piece g) :
    (open Classical in Ell1.single g r) ∈ D.diagonal := by
  classical
  intro h
  by_cases hh : h = g
  · subst h
    simpa only [Ell1.single_apply_self] using hr
  · rw [Ell1.single_apply_of_ne hh]
    exact (D.piece h).zero_mem

theorem wordVal_mem_diagonal {p : G → R} (hp : ∀ g, p g ∈ D.piece g) (l : List G) :
    wordVal p l ∈ D.diagonal := by
  classical
  rw [wordVal_eq]
  exact D.single_mem_diagonal l.prod (D.list_prod_mem hp l)

theorem tsum_mem_diagonal {ι : Type*} {f : ι → Ell1 G R} (hf : ∀ i, f i ∈ D.diagonal) :
    (∑' i, f i) ∈ D.diagonal := by
  by_cases hs : Summable f
  · exact D.isClosed_diagonal.mem_of_tendsto hs.hasSum
      (Filter.Eventually.of_forall fun s => D.diagonal.sum_mem fun i _ => hf i)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact D.diagonal.zero_mem

end ClosedGrading

namespace WordKer

variable {S : Type*} (κ : WordKer G S) (D : ClosedGrading G R)

theorem eval_mem_diagonal {p : G → R} (hp : ∀ g, p g ∈ D.piece g) (i j : S) :
    κ.eval p i j ∈ D.diagonal :=
  D.tsum_mem_diagonal fun l => D.diagonal.toSubmodule.smul_mem _ (D.wordVal_mem_diagonal hp l)

end WordKer

namespace ClosedGrading

variable (D : ClosedGrading G R)

open scoped Matrix.Norms.Operator

def eval {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
    (κ : WordKer G S) (p : Matrix ι ι D.diagonal) : Matrix (S × ι) (S × ι) D.diagonal :=
  fun i j => ⟨(Ell1.matrixEquiv G R ι).symm
      (κ.eval (Ell1.matrixEquiv G R ι (p.map D.diagonal.val)) i.1 j.1) i.2 j.2,
    fun g => κ.eval_mem_diagonal (D.matrix ι) (fun h u v => (p u v).property h) i.1 j.1 g i.2 j.2⟩

@[simp] theorem eval_apply {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
    (κ : WordKer G S) (p : Matrix ι ι D.diagonal) (i j : S × ι) (g : G) :
    (D.eval κ p i j : Ell1 G R) g =
      κ.eval (Ell1.matrixEquiv G R ι (p.map D.diagonal.val)) i.1 j.1 g i.2 j.2 := rfl

end ClosedGrading

end Bost
