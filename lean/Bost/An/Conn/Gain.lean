import Bost.An.Conn.Covariance

/-! # Work of one smooth spatial channel -/
open MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn
variable {Λ : Type} {K : Λ → Λ → ℝ} {T : Finset Λ} {X Y : Λ → ℝ}

theorem pair_abs_fin (hk : ∀ i j, |K i j| ≤ 1)
    (hX : ∀ i ∉ T, X i = 0) (hY : ∀ i ∉ T, Y i = 0) :
    |pair K X Y| ≤ (∑ i ∈ T, |X i|) * (∑ j ∈ T, |Y j|) := by
  rw [pair_fin K _ _ T hX hY, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (hk i j)) (abs_nonneg _)

variable {H : Type} [Group H] {L : WordLen H} {b : ℤ → H} {v : ℤ → ℝ}
  {r r' ε a B d t : ℝ} {E : ℝ → ℝ}

def potential (L : WordLen H) (r : ℝ) (E : ℝ → ℝ) (v : ℤ → ℝ) (b : ℤ → H) (s u : ℝ) :=
  phi L r (avg E v b (s+u))

theorem potential_cont (hr : 0 < r) (hE : ContDiff ℝ ∞ E) (hb : Tame b) (v : ℤ → ℝ) (s : ℝ) :
    Continuous (potential L r E v b s) := by
  obtain ⟨S,hS⟩ := exists_letters hb
  exact continuous_const.max ((qmax_continuous hr S _ (fun x => avg_support hb hS _ _ _)
    (avg_smooth hb hE (w := fun _ : ℝ => v) (fun _ => contDiff_const)
      (contDiff_const.add contDiff_id))).sub continuous_const)

theorem potential_abs (hr : 0 < r) (hE : Dist E t) (hb : Tame b) (hv : Monotone v) (s u : ℝ) :
    |potential L r E v b s u| ≤ 4 := by
  unfold potential phi
  obtain ⟨z,hz⟩ := exists_qmax (L := L) hr (avg E v b (s+u))
  rw [← hz,abs_of_nonneg (le_max_left _ _)]
  exact max_le (by norm_num) (by linarith [score_le_one (L := L) (r := r) (avg_prob hb hE hv (s+u)) z])

variable (A : SpatialChannel L r r' ε a B)

theorem channel_mass {P : H →₀ ℝ} (hP : IsProb P) {S : Finset A.Lab}
    (h : ∀ i ∉ S, A.Y P i = 0) : ∑ i ∈ S, |A.Y P i| ≤ 2 := by
  simp_rw [abs_of_nonneg (A.nonneg P hP _)]
  have hm := A.mass P hP
  rwa [finsum_eq_sum_of_support_subset _ (s := S) (fun i hi => Classical.byContradiction fun hn => hi (h i hn))] at hm

theorem pairing_cont (hb : Tame b) (hE : ContDiff ℝ ∞ E) (v : ℤ → ℝ) (s : ℝ) :
    Continuous (pairing A.toSmoothField A.K E v b s) := by
  obtain ⟨T,hT⟩ := Y_labels A.toSmoothField hb
  have he (z : ℝ × ℝ) : pairing A.toSmoothField A.K E v b s z = ∑ i ∈ T, ∑ j ∈ T,
      A.K i j * A.Y (avg E v b (s+z.1)) i * A.Y (avg E v b (s+z.2)) j :=
    pair_fin _ _ _ T (fun i hi => (hT i hi _ _ _ 0).1) (fun j hj => (hT j hj _ _ _ 0).1)
  rw [funext he]
  have hw : ∀ i, ContDiff ℝ ∞ fun _ : ℝ × ℝ => v i := fun i => contDiff_const
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (Y_smooth A.toSmoothField hb hE (w := fun _ => v) hw
      (contDiff_const.add contDiff_fst) i).continuous).mul
      (Y_smooth A.toSmoothField hb hE (w := fun _ => v) hw (contDiff_const.add contDiff_snd) j).continuous

theorem smooth_gain (hr : 0 < r) (hr' : 0 < r') (hε : 0 ≤ ε)
    (hd : 0 < d) (hd' : d ≤ 1) (hE : Dist E t) (hc : ContDiff ℝ ∞ E)
    (hb : Tame b) (hv : Monotone v) (s : ℝ) :
    wint (potential L r E v b s) - wint (potential L r' (cv d E) v b s)
      - 30 * ε - 152 * CW ^ 2 * d ^ 2 ≤ work A.toSmoothField A.K E d v b s := by
  let P := fun u => avg E v b (s+u)
  let Y := fun u => A.Y (P u)
  let G := pairing A.toSmoothField A.K E v b s
  obtain ⟨T,hT⟩ := Y_labels A.toSmoothField hb
  have hp (u : ℝ) : IsProb (P u) := avg_prob hb hE hv _
  have hs (u : ℝ) (o : A.Lab) (ho : o ∉ T) : Y u o = 0 := (hT o ho _ _ _ 0).1
  have hm (u : ℝ) : ∑ o ∈ T, |Y u o| ≤ 2 := channel_mass A (hp u) (hs u)
  have hy (u : ℝ) (o : A.Lab) : |Y u o| ≤ 2 := by
    by_cases ho : o ∈ T
    · exact (Finset.single_le_sum (f := fun i => |Y u i|) (fun _ _ => abs_nonneg _) ho).trans (hm u)
    simp [hs u o ho]
  have hG (z : ℝ × ℝ) : |G z| ≤ 4 := by
    refine (pair_abs_fin A.K_abs (hs z.1) (hs z.2)).trans ?_
    exact (mul_le_mul (hm z.1) (hm z.2) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hcont : Continuous G := pairing_cont A hb hc v s
  refine covariance_lower hd hd' hcont.measurable hG (hcont.comp (continuous_id.prodMk continuous_id))
    (by positivity) (potential_cont hr hc hb v s) (potential_abs hr hE hb hv s)
    (potential_cont hr' (cv_smooth hd hE.locInt) hb v s) ?_
    (work_ibp A.toSmoothField A.K hd hb hc A.K_symm v s)
  intro w
  obtain ⟨S,hS⟩ := exists_letters hb
  have hpm (h : H) : Measurable (fun u => P u h) :=
    (avg_smooth hb hc (w := fun _ : ℝ => v) (fun _ => contDiff_const)
      (contDiff_const.add contDiff_id) h).continuous.measurable
  have hym (o : A.Lab) : Measurable (fun u => Y u o) :=
    (Y_smooth A.toSmoothField hb hc (w := fun _ : ℝ => v) (fun _ => contDiff_const)
      (contDiff_const.add contDiff_id) o).continuous.measurable
  let := moll_prob hd w
  have hg := A.gain (moll d w) S P (fun u => avg_support hb hS E v (s+u)) hp hpm
    (avg (cv d E) v b (s+w)) (moll_avg hd hb hE v s w)
  rw [moll_integral hd w (fun u => pair A.K (A.Y (P u)) (A.Y (P u))),
    moll_integral hd w (fun u => phi L r (P u))] at hg
  have he : avgPair d G w = pair A.K (fun o => ∫ u, Y u o ∂moll d w)
      (fun o => ∫ u, Y u o ∂moll d w) := moll_pair A.K Y hd w hs hym hy
  rw [he]
  exact hg

end Bost.An.Cn
