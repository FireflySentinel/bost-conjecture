module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Unique
public import Mathlib.Topology.UniformSpace.Matrix

@[expose] public section

noncomputable section
open Matrix
open scoped Matrix.Norms.Operator

namespace Bost.Analytic


variable {A B : Type*} [Ring A] [NormedRing B] [CompleteSpace B] (f : A →+* B)

omit [CompleteSpace B] in
private theorem denseRange_mapMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hf : DenseRange f) : DenseRange (f.mapMatrix : Matrix ι ι A →+* Matrix ι ι B) :=
  DenseRange.piMap fun _ => DenseRange.piMap fun _ => hf

private theorem isUnit_blockDiagonal_iff {E m n : Type*} [Ring E]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {a : Matrix m m E} {d : Matrix n n E} (ha : IsUnit a) :
    IsUnit (fromBlocks a 0 0 d) ↔ IsUnit d := by
  constructor
  · intro h
    obtain ⟨Y, hR, hL⟩ := isUnit_iff_exists.mp h
    rw [← fromBlocks_toBlocks Y, fromBlocks_multiply] at hR hL
    have h1 : (1 : Matrix (m ⊕ n) (m ⊕ n) E).toBlocks₂₂ = 1 := by
      rw [← fromBlocks_one]
      rfl
    refine isUnit_iff_exists.mpr ⟨Y.toBlocks₂₂, ?_, ?_⟩
    · simpa [h1] using congrArg (fun C : Matrix (m ⊕ n) (m ⊕ n) E => C.toBlocks₂₂) hR
    · simpa [h1] using congrArg (fun C : Matrix (m ⊕ n) (m ⊕ n) E => C.toBlocks₂₂) hL
  · intro hd
    obtain ⟨v, hvR, hvL⟩ := isUnit_iff_exists.mp ha
    obtain ⟨w, hwR, hwL⟩ := isUnit_iff_exists.mp hd
    exact isUnit_iff_exists.mpr ⟨fromBlocks v 0 0 w,
      by simp [fromBlocks_multiply, hvR, hwR, fromBlocks_one],
      by simp [fromBlocks_multiply, hvL, hwL, fromBlocks_one]⟩

private theorem isUnit_fromBlocks_iff_of_invertible_corner {E m n : Type*} [Ring E]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (a : Matrix m m E) (b : Matrix m n E) (c : Matrix n m E) (d : Matrix n n E)
    [Invertible a] : IsUnit (fromBlocks a b c d) ↔ IsUnit (d - c * ⅟a * b) := by
  let u : Matrix (m ⊕ n) (m ⊕ n) E := fromBlocks 1 0 (c * ⅟a) 1
  let u' : Matrix (m ⊕ n) (m ⊕ n) E := fromBlocks 1 0 (-(c * ⅟a)) 1
  let v : Matrix (m ⊕ n) (m ⊕ n) E := fromBlocks 1 (⅟a * b) 0 1
  let v' : Matrix (m ⊕ n) (m ⊕ n) E := fromBlocks 1 (-(⅟a * b)) 0 1
  have hu₁ : u * u' = 1 := by simp [u, u', fromBlocks_multiply, fromBlocks_one]
  have hu₂ : u' * u = 1 := by simp [u, u', fromBlocks_multiply, fromBlocks_one]
  have hv₁ : v * v' = 1 := by simp [v, v', fromBlocks_multiply, fromBlocks_one]
  have hv₂ : v' * v = 1 := by simp [v, v', fromBlocks_multiply, fromBlocks_one]
  let D : Matrix (m ⊕ n) (m ⊕ n) E := fromBlocks a 0 0 (d - c * ⅟a * b)
  have he : fromBlocks a b c d = u * D * v := by
    simp only [u, v, D, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one, invOf_mul_self, Matrix.mul_invOf_cancel_left,
      Matrix.mul_assoc, add_sub_cancel]
  have hD : IsUnit D ↔ IsUnit (d - c * ⅟a * b) := isUnit_blockDiagonal_iff (isUnit_of_invertible a)
  apply Iff.trans _ hD
  rw [he]
  constructor
  · intro h
    have h' := ((isUnit_iff_exists.mpr ⟨u, hu₂, hu₁⟩).mul h).mul
      (isUnit_iff_exists.mpr ⟨v, hv₂, hv₁⟩)
    have hcancel : u' * (u * D * v) * v' = D := by
      rw [← mul_assoc u' (u * D) v, ← mul_assoc u' u D, hu₂, one_mul, mul_assoc D v v', hv₁, mul_one]
    exact hcancel ▸ h'
  · intro h
    exact ((isUnit_iff_exists.mpr ⟨u', hu₁, hu₂⟩).mul h).mul (isUnit_iff_exists.mpr ⟨v', hv₁, hv₂⟩)

omit [CompleteSpace B] in
private theorem isUnit_of_mapMatrix_of_unit_pivot (hf : ∀ a, IsUnit (f a) → IsUnit a) {n : ℕ}
    (ih : ∀ X : Matrix (Fin n) (Fin n) A, IsUnit (f.mapMatrix X) → IsUnit X)
    (X : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) A) (hX : IsUnit (f.mapMatrix X))
    (h11 : IsUnit (f (X (.inl ()) (.inl ())))) : IsUnit X := by
  let a := X.toBlocks₁₁
  let b := X.toBlocks₁₂
  let c := X.toBlocks₂₁
  let d := X.toBlocks₂₂
  let e : Matrix Unit Unit A ≃+* A := uniqueRingEquiv
  have ha : IsUnit a := (isUnit_map_iff e a).mp (hf _ h11)
  let : Invertible a := ha.invertible
  let a' := f.mapMatrix a
  let b' := b.map f
  let c' := c.map f
  let d' := f.mapMatrix d
  let : Invertible a' := Invertible.map f.mapMatrix a
  have he : fromBlocks a' b' c' d' = f.mapMatrix X := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  have hX' : IsUnit (fromBlocks a' b' c' d') := he.symm ▸ hX
  have hs : IsUnit (d' - c' * ⅟a' * b') := (isUnit_fromBlocks_iff_of_invertible_corner a' b' c' d').mp hX'
  have hmul : f.mapMatrix (d - c * ⅟a * b) = d' - c' * ⅟a' * b' := by
    rw [map_sub]
    change d' - (c * ⅟a * b).map f = _
    simp only [Matrix.map_mul]
    rfl
  have hS : IsUnit (d - c * ⅟a * b) := ih _ (hmul.symm ▸ hs)
  have h := (isUnit_fromBlocks_iff_of_invertible_corner a b c d).mpr hS
  exact (fromBlocks_toBlocks X) ▸ h

private theorem exists_approxInverse_matrix_pivots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hf : DenseRange f) (i : ι) (X : Matrix ι ι A) (hX : IsUnit (f.mapMatrix X)) :
    ∃ Y : Matrix ι ι A,
      (IsUnit (f.mapMatrix (X * Y)) ∧ IsUnit (f ((X * Y) i i))) ∧
      (IsUnit (f.mapMatrix (Y * X)) ∧ IsUnit (f ((Y * X) i i))) := by
  let x := f.mapMatrix X
  let S : Set (Matrix ι ι B) := {M | IsUnit M ∧ IsUnit (M i i)}
  let : HasSummableGeomSeries (Matrix ι ι B) :=
    @instHasSummableGeomSeriesOfCompleteSpace (Matrix ι ι B) Matrix.linftyOpNonUnitalNormedRing
      (by exact inferInstanceAs (CompleteSpace (ι → ι → B)))
  have hp : IsOpen ((fun M : Matrix ι ι B => M i i) ⁻¹' {b : B | IsUnit b}) :=
    (Units.isOpen (R := B)).preimage (continuous_apply_apply i i)
  have hS : IsOpen S := (Units.isOpen (R := Matrix ι ι B)).inter hp
  have h1 : (1 : Matrix ι ι B) ∈ S := ⟨isUnit_one, by simp⟩
  let T := (x * ·) ⁻¹' S ∩ (· * x) ⁻¹' S
  have hT : IsOpen T := (hS.preimage (continuous_const.mul continuous_id)).inter
    (hS.preimage (continuous_id.mul continuous_const))
  obtain ⟨z, hzR, hzL⟩ := isUnit_iff_exists.mp hX
  have hz : z ∈ T := by
    change x * z ∈ S ∧ z * x ∈ S
    rw [show x * z = 1 from hzR, show z * x = 1 from hzL]
    exact ⟨h1, h1⟩
  obtain ⟨Y, hY⟩ := (denseRange_mapMatrix f hf).exists_mem_open hT ⟨z, hz⟩
  change (IsUnit (x * f.mapMatrix Y) ∧ IsUnit ((x * f.mapMatrix Y) i i)) ∧
    (IsUnit (f.mapMatrix Y * x) ∧ IsUnit ((f.mapMatrix Y * x) i i)) at hY
  have heR : f.mapMatrix (X * Y) = x * f.mapMatrix Y := map_mul f.mapMatrix X Y
  have heL : f.mapMatrix (Y * X) = f.mapMatrix Y * x := map_mul f.mapMatrix Y X
  refine ⟨Y, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact heR.symm ▸ hY.1.1
  · change IsUnit ((f.mapMatrix (X * Y)) i i)
    rw [heR]
    exact hY.1.2
  · exact heL.symm ▸ hY.2.1
  · change IsUnit ((f.mapMatrix (Y * X)) i i)
    rw [heL]
    exact hY.2.2

private theorem isUnit_of_dense_mapMatrix_fin (hd : DenseRange f) (hf : ∀ a, IsUnit (f a) → IsUnit a) :
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) A), IsUnit (f.mapMatrix X) → IsUnit X := by
  intro n
  induction n with
  | zero =>
    intro X _
    exact (Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) A) X) ▸ isUnit_one
  | succ n ih =>
    intro X hX
    let e : Fin (n + 1) ≃ Unit ⊕ Fin n := (finSuccEquiv n).trans
      ((Equiv.optionEquivSumPUnit (Fin n)).trans (Equiv.sumComm _ _))
    let P := reindexRingEquiv A e X
    have he : f.mapMatrix P = reindexRingEquiv B e (f.mapMatrix X) := rfl
    have hP : IsUnit (f.mapMatrix P) := he.symm ▸ hX.map (reindexRingEquiv B e)
    obtain ⟨Q, ⟨hPQ, hp⟩, hQP, hq⟩ := exists_approxInverse_matrix_pivots f hd (.inl ()) P hP
    have hR := isUnit_of_mapMatrix_of_unit_pivot f hf ih (P * Q) hPQ hp
    have hL := isUnit_of_mapMatrix_of_unit_pivot f hf ih (Q * P) hQP hq
    obtain ⟨r, hr⟩ := hR.exists_right_inv
    obtain ⟨l, hl⟩ := hL.exists_left_inv
    exact (isUnit_map_iff (reindexRingEquiv A e) X).mp (isUnit_iff_exists_and_exists.mpr
      ⟨⟨Q * r, by rw [← mul_assoc, hr]⟩, ⟨l * Q, by rw [mul_assoc, hl]⟩⟩)

theorem isUnit_dense_mapMatrix_iff (hd : DenseRange f) (hf : ∀ a, IsUnit (f a) → IsUnit a)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι A) :
    IsUnit (f.mapMatrix X) ↔ IsUnit X := by
  refine ⟨fun h => ?_, fun h => h.map f.mapMatrix⟩
  let e := Fintype.equivFin ι
  apply (isUnit_map_iff (reindexRingEquiv A e) X).mp
  apply isUnit_of_dense_mapMatrix_fin f hd hf
  exact h.map (reindexRingEquiv B e)

end Bost.Analytic
