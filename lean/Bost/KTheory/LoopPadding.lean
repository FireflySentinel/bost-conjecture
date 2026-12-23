module

public import Bost.KTheory.HigmanLinearization

@[expose] public noncomputable section
open Matrix Bost.KTheory
open scoped Classical Matrix.Norms.Operator unitInterval

namespace Bost.KTheory.Toeplitz

variable {R : Type*} [NormedRing R]
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]


def padLoopUnit (κ : Type) [Fintype κ] [DecidableEq κ] (u : (Matrix ι ι R)ˣ) :
    (Matrix (ι⊕κ) (ι⊕κ) R)ˣ := clutchDiagUnit u 1

theorem continuous_padLoopUnit [CompleteSpace R] : Continuous (padLoopUnit (R := R) (ι:=ι) κ) :=
  continuous_diagUnit.comp (continuous_id.prodMk continuous_const)

def reindexLoopUnit (e : ι≃κ) (u : (Matrix ι ι R)ˣ) : (Matrix κ κ R)ˣ :=
  Units.map (Matrix.reindexRingEquiv R e).toRingHom.toMonoidHom u

theorem reindexLoopUnit_val (e : ι≃κ) (u : (Matrix ι ι R)ˣ) :
    (reindexLoopUnit e u).val=u.val.submatrix e.symm e.symm := rfl

theorem continuous_reindexLoopUnit [CompleteSpace R] (e : ι≃κ) : Continuous (reindexLoopUnit (R := R) e) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun u : (Matrix ι ι R)ˣ => u.val.submatrix e.symm e.symm
  exact Units.continuous_val.matrix_submatrix _ _

theorem reindexLoopUnit_trans (e : ι≃κ) (f : κ≃τ) (u : (Matrix ι ι R)ˣ) :
    reindexLoopUnit f (reindexLoopUnit e u)=reindexLoopUnit (e.trans f) u := by
  apply Units.ext
  rfl

theorem reindex_pad_assoc (u : (Matrix ι ι R)ˣ) :
    reindexLoopUnit (Equiv.sumAssoc ι κ τ) (padLoopUnit τ (padLoopUnit κ u))=padLoopUnit (κ⊕τ) u := by
  apply Units.ext
  rw [reindexLoopUnit_val]
  change (fromBlocks (fromBlocks u.val 0 0 (1:Matrix κ κ R)) 0 0 (1:Matrix τ τ R)).submatrix
    (Equiv.sumAssoc ι κ τ).symm (Equiv.sumAssoc ι κ τ).symm = _
  ext (i|i|i) (j|j|j) <;> simp [padLoopUnit,clutchDiagUnit,Equiv.sumAssoc,Matrix.one_apply]

theorem reindex_pad_right (e : κ≃τ) (u : (Matrix ι ι R)ˣ) :
    reindexLoopUnit (Equiv.sumCongr (Equiv.refl ι) e) (padLoopUnit κ u)=padLoopUnit τ u := by
  apply Units.ext
  rw [reindexLoopUnit_val]
  ext (i|i) (j|j) <;> simp [padLoopUnit,clutchDiagUnit,Equiv.sumCongr,Matrix.one_apply]

def padAssocEquiv (ι : Type) [Fintype ι] (n : ℕ) :
    ((ι⊕ι)⊕Fin n) ≃ (ι⊕Fin (Fintype.card ι+n)) :=
  (Equiv.sumAssoc ι ι (Fin n)).trans (Equiv.sumCongr (Equiv.refl ι)
    ((Equiv.sumCongr (Fintype.equivFin ι) (Equiv.refl (Fin n))).trans finSumFinEquiv))

theorem reindex_padAssoc (u : (Matrix ι ι R)ˣ) (n : ℕ) :
    reindexLoopUnit (padAssocEquiv ι n) (padLoopUnit (Fin n) (padLoopUnit ι u))=
      padLoopUnit (Fin (Fintype.card ι+n)) u := by
  unfold padAssocEquiv
  rw [← reindexLoopUnit_trans,reindex_pad_assoc,reindex_pad_right]

theorem homotopy_trans_fiber_eq {Z D : Type*} [TopologicalSpace Z] [TopologicalSpace D]
    {a b c : C(Z,D)} (H : a.Homotopy b) (K : b.Homotopy c) {x y : Z}
    (hH : ∀ s, H (s,x)=H (s,y)) (hK : ∀ s, K (s,x)=K (s,y)) (s : I) :
    (H.trans K) (s,x)=(H.trans K) (s,y) := by
  rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
  split
  · simp_all only
  · simp_all only

end Bost.KTheory.Toeplitz
