import Bost.An.Finite.Coeff

/-! # Vanishing of the discarded inputs on nearby charts -/
noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : Chart H} {t : Fin x.m → ℝ} {P Q : Piece}

def mask (A : Type*) [NormedRing A] (i : d.Index) : d.Mat A :=
  Matrix.diagonal fun j => if d.closePair i j then (0:A) else 1

theorem mask_mul [CompleteSpace A] (p : H → A) (P : Piece) (i k : d.Index) :
    (d.mat p P 1 - (d.cutKer P).eval p) i k =
      (d.mat p P 1 * d.mask (Ell1 H A) i) i k := by
  rw [Matrix.sub_apply,d.cut_apply,mask,Matrix.mul_diagonal]
  by_cases h : d.closePair i k <;> simp [h]

omit [NormedAlgebra ℝ A] in
theorem mask_norm (h1 : ‖(1:A)‖ ≤ 1) (i : d.Index) :
    ‖d.mask A i‖ ≤ 1 := by
  refine Ell1.matrix_norm_le zero_le_one fun j => ?_
  rw [Finset.sum_eq_single j]
  · rw [mask,Matrix.diagonal_apply_eq]
    split
    · simp
    · exact h1
  · intro k _ hk; simp [mask,Ne.symm hk]
  · simp

theorem mask_copy (A : Type*) [NormedRing A] {i j : d.Index} (h : d.closePair i j) :
    copyRow j (d.mask A i) = 0 := by
  ext l k
  by_cases he : j = k
  · subst k; simp [mask,h]
  · simp [he,mask]

theorem mask_zero (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] (i : d.Index)
    {y : Chart H} {u : Fin y.m → ℝ} (hu : u ∈ simplex y.m)
    (hl : 2 ≤ time u y.m) (hn : Near d.A ((d.chart i).clock (d.atNode i).val u)
      ((d.chart i).path y.g) 0 (time u y.m) d.δ) :
    ev y u (d.lift (d.mask A i)) = 0 := by
  rw [d.ev_lift _ hu]
  by_cases hy : y ∈ d.keptCharts
  · rw [d.interp_in _ hy]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hw : (d.mesh y).weight j u = 0
    · rw [hw,zero_smul]
    have hh := d.near_z (y:=y) (d.atNode i).property hu hl hn
    have hz := ((d.mesh y).near j u hu hw).2 hh.1
    have he : d.closePair i (d.node hy j) := by
      rw [closePair,two_mul]
      refine (dist1_triangle _ (endPt y.g • d.z y ⟨u,hu⟩) _).trans (add_le_add hh.2 ?_)
      change dist1 (endPt y.g • d.z y ⟨u,hu⟩) (endPt y.g • d.z y j.val) ≤ ε
      rwa [dist1_smul]
    rw [d.mask_copy A he,smul_zero]
  · exact d.interp_out _ hy u

theorem time_lower (hP : P.Long) (ht : t ∈ simplex x.m)
    {y : Chart H} {u : Fin y.m → ℝ} (hu : u ∈ simplex y.m)
    (he : d.kernel 1 P x t y.g y.J u ≠ 0) : 2 ≤ time u y.m := by
  have hh := (d.kernel_length hP ht hu he).1
  rwa [Kernel.len,zero_add,x.clock_nonneg t u (by omega),x.clock_zero,sub_zero] at hh

end Bost.An.Rows.Scale
