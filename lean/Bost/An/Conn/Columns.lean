import Bost.An.Conn.Sheets

/-! # The weighted columns and their Fisher information -/
open MeasureTheory Set
noncomputable section
namespace Bost.An.Cn
namespace Sheet

theorem interval {T : Type} [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T]
    {g : T × ℝ → ℝ} (hg : ∀ o, Measurable fun x => g (o,x))
    {a c B : ℝ} (hac : a ≤ c) (hs : ∀ u, u ∉ Icc a c → ∀ o, g (o,u) = 0)
    (hb : ∀ u, ∑ o, g (o,u)^2 ≤ B) :
    MemLp g 2 (vol T) ∧ ∫ z, g z ^ 2 ∂vol T ≤ B * (c-a) := by
  have h : Integrable ((Icc a c).indicator (fun _ : ℝ => B)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hp (x : ℝ) : ∑ o, g (o,x)^2 ≤ (Icc a c).indicator (fun _ : ℝ => B) x := by
    by_cases hx : x ∈ Icc a c
    · rw [indicator_of_mem hx]; exact hb x
    · simp [indicator_of_notMem hx,hs x hx]
  have hn := norm (fun o : T => measurableEmbedding_prodMk_left (β := ℝ) o) (g := g) hg h hp
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc_of_le hac,
    smul_eq_mul,mul_comm (c-a)] at hn
  exact hn
end Sheet

namespace Fisher
variable {H : Type} [Group H] {L : WordLen H} {r r' ε a B : ℝ}
  (A : SpatialChannel L r r' ε a B) (T : Finset A.Lab) {b : ℤ → H} {v : ℤ → ℝ}
  {E : ℝ → ℝ} {f : Fix} {p : Par L f} {n : ℕ}

def col (E : ℝ → ℝ) (b : ℤ → H) (v : ℤ → ℝ) (c : ℝ) (i : ℤ) (z : T × ℝ) :=
  c * dY A.toSmoothField E v b i z.2 z.1 / √(A.Y (avg E v b z.2) z.1)

theorem density {P : H →₀ ℝ} (hP : IsProb P) (hT : ∀ o ∉ T, A.Y P o = 0)
    (b : ℤ → H) (i : ℤ) :
    ∑ o : T, (dirD A.Y [jmp b i] P o)^2 / A.Y P o ≤ (a * ell L b i)^2 := by
  have h := A.fisher P hP (b i) (b (i+1))
  rw [finsum_eq_sum_of_support_subset _ (s := T)] at h
  · rw [Finset.sum_coe_sort T (fun o => (dirD A.Y [jmp b i] P o)^2 / A.Y P o)]
    exact h
  · intro o ho
    by_contra he
    exact ho (by simp [hT o he])

theorem col_sq {u : ℝ} (hP : IsProb (avg E v b u))
    (hT : ∀ o ∉ T, A.Y (avg E v b u) o = 0) (c : ℝ) (i : ℤ) :
    ∑ o : T, col A T E b v c i (o,u)^2 ≤
      (c * deriv E (u-v i))^2 * (a * ell L b i)^2 := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (density A T hP hT b i) (sq_nonneg (c * deriv E (u-v i))))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  simp only [col,dY,div_pow,Real.sq_sqrt (A.nonneg _ hP o)]
  ring

variable [MeasurableSpace A.Lab] [MeasurableSingletonClass A.Lab]
theorem col_norm (hn : p.Adm n) {j : ℕ} (hj : j ≤ p.lev n) (hb : Tame b)
    (hv : Monotone v) (hT : ∀ o ∉ T, ∀ u, A.Y (avg (p.E n j) v b u) o = 0)
    (c : ℝ) (i : ℤ) :
    MemLp (col A T (p.E n j) b v c i) 2 (Sheet.vol T) ∧
    ∫ z, col A T (p.E n j) b v c i z ^ 2 ∂Sheet.vol T ≤
      4 * (Cmu 1)^2 * c^2 * (a * ell L b i)^2 / p.dl n j := by
  have hd := hn.dl_pos j
  have hm (o : T) : Measurable fun x => col A T (p.E n j) b v c i (o,x) := by
    have hy := Y_smooth A.toSmoothField hb (hn.E_smooth j) (w := fun _ : ℝ => v)
      (fun _ => contDiff_const) contDiff_id o
    have ht := dY_smooth A.toSmoothField hb (hn.E_smooth j) (w := fun _ : ℝ => v)
      (fun _ => contDiff_const) contDiff_id i o
    exact (measurable_const.mul ht.continuous.measurable).div hy.continuous.measurable.sqrt
  have hs (u : ℝ) (hu : u ∉ Icc (v i - 2*p.dl n j) (v i + 2*p.dl n j)) (o : T) :
      col A T (p.E n j) b v c i (o,u) = 0 := by
    have hh : 2*p.dl n j < |u-v i| := by
      by_contra! he
      rw [abs_le] at he
      exact hu ⟨by linarith [he.1],by linarith [he.2]⟩
    simp [col,dY,hn.E_deriv_out _ hh]
  have hp (u : ℝ) : ∑ o : T, col A T (p.E n j) b v c i (o,u)^2 ≤
      c^2 * ((p.dl n j)⁻¹ * Cmu 1)^2 * (a * ell L b i)^2 := by
    refine (col_sq A T (avg_prob hb (hn.E_dist hj) hv u) (fun o ho => hT o ho u) c i).trans ?_
    rw [mul_pow]
    have he : |deriv (p.E n j) (u-v i)| ≤ (p.dl n j)⁻¹ * Cmu 1 := by
      simpa [Par.E,iteratedDeriv_one] using cdf_iter_bound hn.dl_pos j 1 (u-v i)
    gcongr ?_ * _
    gcongr _ * ?_
    exact sq_le_sq.mpr (he.trans (le_abs_self _))
  obtain ⟨hi,he⟩ := Sheet.interval hm (by linarith) hs hp
  refine ⟨hi,he.trans (le_of_eq ?_)⟩
  field_simp
  ring

end Fisher
end Bost.An.Cn
