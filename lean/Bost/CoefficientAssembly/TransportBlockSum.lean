module

public import Bost.CoefficientAssembly.TransportStabilization

@[expose] public section

noncomputable section
open scoped Classical
open CategoryTheory CategoryTheory.Idempotents Matrix

namespace Bost.CrossedProduct

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {X : Type*} [MulAction G X] [TopologicalSpace X] {α : IsometricAction 𝕜 G A}

def rectSum {n m n' m' : ℕ} (p : Matrix (Fin n) (Fin m) (CrossedProduct α))
    (q : Matrix (Fin n') (Fin m') (CrossedProduct α)) :
    Matrix (Fin (n+n')) (Fin (m+m')) (CrossedProduct α) :=
  (fromBlocks p 0 0 q).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem rectSum_mul {n m k n' m' k' : ℕ} (p : Matrix (Fin n) (Fin m) (CrossedProduct α))
    (q : Matrix (Fin n') (Fin m') (CrossedProduct α))
    (u : Matrix (Fin m) (Fin k) (CrossedProduct α))
    (v : Matrix (Fin m') (Fin k') (CrossedProduct α)) :
    rectSum p q * rectSum u v = rectSum (p * u) (q * v) := by
  rw [rectSum, rectSum, Matrix.submatrix_mul_equiv]
  simp [rectSum, Matrix.fromBlocks_multiply]

theorem rectSum_matches {n m n' m' : ℕ} {s : Fin m → X} {t : Fin n → X}
    {s' : Fin m' → X} {t' : Fin n' → X}
    {p : Matrix (Fin n) (Fin m) (CrossedProduct α)} {q : Matrix (Fin n') (Fin m') (CrossedProduct α)}
    (h : MatchesPositions t s p) (h' : MatchesPositions t' s' q) :
    MatchesPositions (Sum.elim t t' ∘ finSumFinEquiv.symm) (Sum.elim s s' ∘ finSumFinEquiv.symm)
      (rectSum p q) := by
  intro i j g he
  change fromBlocks p 0 0 q (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) g ≠ 0 at he
  change Sum.elim t t' (finSumFinEquiv.symm i) = g • Sum.elim s s' (finSumFinEquiv.symm j)
  generalize finSumFinEquiv.symm i = a at he ⊢
  generalize finSumFinEquiv.symm j = b at he ⊢
  rcases a with (a | a) <;> rcases b with (b | b)
  · exact h a b g he
  · exact (he rfl).elim
  · exact (he rfl).elim
  · exact h' a b g he

def transportSumArrow {p q r s : TransportIdempotents α X} (u : p ⟶ r) (v : q ⟶ s) :
    transportSum p q ⟶ transportSum r s := by
  let f := (transportIsoEquiv u).val.1
  let fi := (transportIsoEquiv u).val.2
  let g := (transportIsoEquiv v).val.1
  let gi := (transportIsoEquiv v).val.2
  refine transportIsoEquiv.symm ⟨(rectSum f g, rectSum fi gi), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rectSum_matches (transportIsoEquiv u).property.1 (transportIsoEquiv v).property.1
  · exact rectSum_matches (transportIsoEquiv u).property.2.1 (transportIsoEquiv v).property.2.1
  · change rectSum r.of.p.val s.of.p.val * (rectSum f g * rectSum p.of.p.val q.of.p.val) = rectSum f g
    rw [rectSum_mul, rectSum_mul, (transportIsoEquiv u).property.2.2.1, (transportIsoEquiv v).property.2.2.1]
  · change rectSum p.of.p.val q.of.p.val * (rectSum fi gi * rectSum r.of.p.val s.of.p.val) = rectSum fi gi
    rw [rectSum_mul, rectSum_mul, (transportIsoEquiv u).property.2.2.2.1, (transportIsoEquiv v).property.2.2.2.1]
  · change rectSum fi gi * rectSum f g = rectSum p.of.p.val q.of.p.val
    rw [rectSum_mul, (transportIsoEquiv u).property.2.2.2.2.1, (transportIsoEquiv v).property.2.2.2.2.1]
  · change rectSum f g * rectSum fi gi = rectSum r.of.p.val s.of.p.val
    rw [rectSum_mul, (transportIsoEquiv u).property.2.2.2.2.2, (transportIsoEquiv v).property.2.2.2.2.2]

def transportSumFunctor :
    TransportIdempotents α X × TransportIdempotents α X ⥤ TransportIdempotents α X where
  obj p := transportSum p.1 p.2
  map u := transportSumArrow u.1 u.2
  map_id _ := rfl
  map_comp u v := by
    apply Core.hom_ext
    apply Karoubi.hom_ext
    apply Subtype.ext
    change rectSum (v.1.iso.hom.f.val * u.1.iso.hom.f.val) (v.2.iso.hom.f.val * u.2.iso.hom.f.val) =
      rectSum v.1.iso.hom.f.val v.2.iso.hom.f.val * rectSum u.1.iso.hom.f.val u.2.iso.hom.f.val
    exact (rectSum_mul _ _ _ _).symm

theorem continuous_rectSum {n m n' m' : ℕ} :
    Continuous fun u : Matrix (Fin n) (Fin m) (CrossedProduct α) ×
      Matrix (Fin n') (Fin m') (CrossedProduct α) => rectSum u.1 u.2 := by
  refine continuous_matrix fun i j => ?_
  change Continuous fun u : Matrix (Fin n) (Fin m) (CrossedProduct α) ×
      Matrix (Fin n') (Fin m') (CrossedProduct α) =>
        fromBlocks u.1 0 0 u.2 (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  rcases finSumFinEquiv.symm i with (a | a) <;> rcases finSumFinEquiv.symm j with (b | b)
  · exact continuous_fst.matrix_elem a b
  · exact continuous_const
  · exact continuous_const
  · exact continuous_snd.matrix_elem a b

end Bost.CrossedProduct
