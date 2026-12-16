import Bost.An.Conn.RawBounds

/-! # The raw curvature as a family indexed by time and cut directions -/
open MeasureTheory Set Filter
noncomputable section
namespace Bost.An.Cn.Var
variable {H : Type} [Group H] {b : ℤ → H} {v : Path} {T : Finset ℤ}
  {d : ℝ} (L : WordLen H) (r : ℝ)

theorem testJump_abs (b : ℤ → H) (i : ℤ) (x : H) : |testJump L r b i x| ≤ 1 := by
  unfold testJump K0
  exact abs_sub_le_iff.mpr ⟨sub_le_self _ (tent_nonneg _ _) |>.trans (tent_le_one _ _),
    sub_le_self _ (tent_nonneg _ _) |>.trans (tent_le_one _ _)⟩

theorem raw_bound (hd : 0 < d) (hb : Tame b) (hv : Monotone v) (s : ℝ) (i : ℤ) :
    |raw L r d v b s i| ≤ 1 := by
  rw [raw_integral L r hd hb hv,abs_mul,abs_mul]
  have hs (w : ℝ) (hw : w ∉ Icc (-1) 0) : jumpLag d (v i-s) w *
      ev (testJump L r b i) (stepP v b s w) = 0 := by
    have hh : w ∉ Ioo (-(3/4)) (-(1/4)) := fun h => hw ⟨by linarith [h.1],by linarith [h.2]⟩
    simp [jumpLag,psi_zero hh]
  have hi := supp_integral_bound (C := 1) (by norm_num) hs (fun w _ => by
    unfold jumpLag
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity)
      (ev_le (testJump_abs L r b i) (avg_prob hb heav_dist hv (s+w)))).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (U_abs hd _)).trans (abs_psi_le _)))
  norm_num at hi
  exact (mul_le_of_le_one_right (by positivity) hi).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_psi_le _)).trans (by norm_num))

theorem rawM_piece (d : ℝ) (b : ℤ → H) (i m : ℤ) (v : Path) (s : ℝ) :
    rawM L r d v b s i m = win i v s * (piece d i m v s *
      (testJump L r b i (b m) - testJump L r b i (b (m+1)))) := by
  unfold rawM K0J win piece testJump
  unfold win
  ring

def rawB (d : ℝ) (b : ℤ → H) (T : Finset ℤ) (i : ℤ) (v : Path) (s : ℝ) :=
  win i v s * row d T b (testJump L r b i) (fun w => psi (w-s)) v i

theorem rawM_sum (d : ℝ) (b : ℤ → H) (T : Finset ℤ) (i : ℤ) (v : Path) (s : ℝ) :
    ∑ m ∈ T, rawM L r d v b s m i = -rawB L r d b T i v s := by
  rw [rawB,row,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [rawM_skew L _ _ _ _ _ m i,rawM_piece]
  rfl

theorem rawB_le (hd : 0 < d) (hb : Tame b) (hv : Monotone v)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (s : ℝ) (i : ℤ) :
    |rawB L r d b T i v s| ≤ 10*CW := by
  rw [rawB,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_psi_le _)).trans
    (row_bound hd hb hv hT (testJump_abs L r b i) (window_psi s) i)

theorem rawB_deriv (hd : 0 < d) (hd' : d ≤ 1) (hb : Tame b) (hv : Monotone v)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (a : Axis) (s : ℝ) (i : ℤ) :
    BoundD a v s (rawB L r d b T i) (36*rawD d) :=
  win_mul_deriv (i := i) hd hd' (row_bound hd hb hv hT (testJump_abs L r b i) (window_psi s) i)
    (row_deriv_bound hd hd' hb hv hT (testJump_abs L r b i) a s i)

theorem rawM_deriv (hd : 0 < d) (hd' : d ≤ 1) (v : Path) (b : ℤ → H)
    (a : Axis) (s : ℝ) (i m : ℤ) :
    BoundD a v s (fun v s => rawM L r d v b s i m) (36*rawD d) := by
  simp_rw [rawM_piece]
  obtain ⟨h,h'⟩ := piece_bounds (b := b) (v := v) hd hd' (testJump_abs L r b i) a s i m
  exact win_mul_deriv (i := i) hd hd' h h'

end Bost.An.Cn.Var
