import Bost.An.Finite.Pair

/-! # Evaluation at the flat connection -/
noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : Chart H} {t : Fin x.m → ℝ} {P Q : Piece}

open Kernel
variable {m : ℕ} {J : Finset ℤ} {y : Chart H}

theorem conn_flat : Kernel.Flat (d.conn 0) := d.A.toConn.scale_flat

theorem kernel_flat (P : Piece) (x : Chart H) (t : Fin x.m → ℝ)
    (g : Fin (m+1) → H) (J : Finset ℤ) (u : Fin m → ℝ) :
    d.kernel 0 P x t g J u = weighted P (d.conn 0) L d.n d.ρ d.ζ
      (x.clock t u) (x.path g) m x.mark J := by
  rw [kernel,Chart.entry,coeff,conn,Conn.scale_logZ]
  simp

omit [Group H] in
theorem mark_empty (x : Chart H) : x.mark = ∅ ↔ x.J = ∅ := by
  simp [Chart.mark]

theorem weight_future (x y : Chart H) (t : Fin x.m → ℝ) (s : Fin y.m → ℝ)
    (g : Fin (m+1) → H) (hJ : J ∈ choices m) (u : Fin m → ℝ) :
    Z L d.n d.ρ d.ζ (x.clock t u) (x.path g) J =
      Z L d.n d.ρ d.ζ (y.clock s u) (y.path g) J := by
  have hp (i : ℤ) (hi : i ∈ J) : 0 < i := (Finset.mem_Ioo.mp (mem_choices.mp hJ hi)).1
  unfold Z Wt
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have h := hp i hi
  have hn : nbr d.n d.ρ (x.clock t u) J i = nbr d.n d.ρ (y.clock s u) J i := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [x.clock_nonneg t u h.le,y.clock_nonneg s u h.le,
      x.clock_nonneg t u (hp j hj).le,y.clock_nonneg s u (hp j hj).le]
  simp only [hn,ell,Chart.path,ite_eq_right (not_le.mpr h),ite_eq_right (by omega : ¬ i+1 ≤ 0)]

theorem r_vanish (hx : x.J ≠ ∅) (t : Fin x.m → ℝ)
    (g : Fin (m+1) → H) (hJ : J ∈ choices m) (u : Fin m → ℝ) :
    d.kernel 0 .r x t g J u = 0 := by
  have hh : x.mark.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt (mark_empty x).mp hx)
  rw [d.kernel_flat,weighted,Piece.form,d.conn_flat.R_entry _ _ x.old hh (mem_choices.mp hJ)]
  simp

theorem r_equal (hx : x.J = ∅) (hy : y.J = ∅) (t : Fin x.m → ℝ) (s : Fin y.m → ℝ)
    (g : Fin (m+1) → H) (hJ : J ∈ choices m) (u : Fin m → ℝ) :
    d.kernel 0 .r x t g J u = d.kernel 0 .r y s g J u := by
  have hr := d.conn_flat.R_const (x.path g) (y.path g) (x.clock t u) (y.clock s u) m 0
    (fun i hi => (x.clock_nonneg t u hi).trans (y.clock_nonneg s u hi).symm)
  rw [d.kernel_flat,d.kernel_flat,weighted,weighted,Piece.form,Piece.form,hr,
    d.weight_future x y t s g hJ u,(mark_empty x).mpr hx,(mark_empty y).mpr hy]
  simp [Z,Wt]

theorem s_vanish (ht : t ∈ simplex x.m) (g : Fin (m+1) → H) {u : Fin m → ℝ}
    (hu : u ∈ simplex m) : d.kernel 0 .s x t g ∅ u = 0 := by
  rw [d.kernel_flat,weighted,Piece.form,d.conn_flat.S_entry _ (x.track ht hu g).mono x.old
    (Finset.empty_subset _) (by simp)]
  simp

theorem r_scalar (hx : x.J = ∅) (t : Fin x.m → ℝ)
    (g : Fin (m+1) → H) (u : Fin m → ℝ) :
    d.kernel 0 .r x t g ∅ u = if m = 1 then -deriv cut (time u 1) else 0 := by
  rw [d.kernel_flat,weighted,Piece.form,(mark_empty x).mpr hx,d.conn_flat.RJ,
    x.clock_zero,x.clock_nonneg t u (by norm_num : (0:ℤ) ≤ 1)]
  simp [Z,Wt]

def blank (i : d.Index) := (d.chart i).J = ∅
theorem blank_base : d.blank d.baseIndex := by rw [blank,d.chart_base]; rfl

theorem entry_r (i j : d.Index) :
    d.entry 0 .r i j = if d.blank i then d.entry 0 .r d.baseIndex j else 0 := by
  split
  · rename_i h
    simp only [entry,density,d.r_equal h d.blank_base (d.atNode i).val
      (d.atNode d.baseIndex).val _ (d.chart j).sub]
  · rename_i h
    unfold entry density
    simp only [d.r_vanish h _ _ (d.chart j).sub,zero_mul,integral_zero]

theorem entry_s (i j : d.Index) (h : d.blank j) : d.entry 0 .s i j = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
  rw [density,show (d.chart j).J = ∅ from h,d.s_vanish (d.atNode i).property _ hu,zero_mul]

theorem mat_r (p : H → A) (i j : d.Index) :
    d.mat p .r 0 i j = if d.blank i then d.mat p .r 0 d.baseIndex j else 0 := by
  rw [d.mat_apply,d.mat_apply,d.entry_r]
  split <;> simp

theorem mat_s (p : H → A) (i j : d.Index) (h : d.blank j) :
    d.mat p .s 0 i j = 0 := by
  rw [d.mat_apply,d.entry_s i j h,zero_smul]

theorem mat_sr [CompleteSpace A] (p : H → A) : d.mat p .s 0 * d.mat p .r 0 = 0 := by
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : d.blank k
  · rw [d.mat_s p _ k h,zero_mul]
  · rw [d.mat_r p k j,ite_eq_right h,mul_zero]

end Bost.An.Rows.Scale
