import Bost.An.Conn.RawLag

/-! # Evaluation of the raw coefficients by integration against the step path -/
open MeasureTheory Set Filter
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {b : ℤ → H} {T : Finset ℤ} {v : ℤ → ℝ} {d : ℝ}

def stepP (v : ℤ → ℝ) (b : ℤ → H) (s u : ℝ) := avg heav v b (s+u)

omit [Group H] in
theorem step_eval (hb : Tame b) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T)
    (φ : H → ℝ) (v : ℤ → ℝ) (s u : ℝ) :
    ev φ (stepP v b s u) = φ (bL b) - ∑ i ∈ T, heav (u-(v i-s)) * (φ (b i)-φ (b (i+1))) := by
  rw [stepP,ev_avg hb,finsum_eq_sum_of_support_subset _ (s := T)]
  · simp only [show ∀ i, s+u-v i = u-(v i-s) by intro i; ring]
  · intro i hi
    exact hT i fun h => hi (by simp [h])

omit [Group H] in
theorem before_eval (hb : Tame b) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T)
    (φ : H → ℝ) (j : ℤ) :
    ∑ i ∈ T, before j i * (φ (b i)-φ (b (i+1))) = φ (bL b) - φ (b (j+1)) := by
  have h := congrArg (ev φ) (jsum_le hb j)
  rw [map_jsum hb,map_sub,ev_single,ev_single] at h
  simp only [ev_jmp,smul_eq_mul,one_mul] at h
  rw [finsum_eq_sum_of_support_subset _ (s := T)] at h
  · exact h
  · exact fun i hi => hT i fun he => hi (by simp [he])

omit [Group H] in
theorem midpoint_eval (hb : Tame b) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T)
    (φ : H → ℝ) (i : ℤ) (hφ : φ (b i) + φ (b (i+1)) = 0) :
    ∑ m ∈ T, midpoint i m * (φ (b m)-φ (b (m+1))) = φ (bL b) := by
  simp only [midpoint,div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib,
    before_eval hb hT φ,sub_add_cancel]
  linarith

theorem step_lag_int (hd : 0 < d) (hb : Tame b) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T)
    (φ : H → ℝ) (v : ℤ → ℝ) (s x : ℝ) :
    Integrable (fun w => jumpLag d x w * ev φ (stepP v b s w)) ∧
      (∫ w, jumpLag d x w * ev φ (stepP v b s w)) =
      (∫ w, jumpLag d x w) * φ (bL b) -
        ∑ m ∈ T, (∫ w in Ioi (v m-s), jumpLag d x w) * (φ (b m) - φ (b (m+1))) := by
  let g := jumpLag d x
  let c := fun m => φ (b m) - φ (b (m+1))
  have hi := jumpLag_int hd x
  have he (w : ℝ) : g w * ev φ (stepP v b s w) = g w * φ (bL b) -
      ∑ m ∈ T, g w * heav (w-(v m-s)) * c m := by
    rw [step_eval hb hT, mul_sub,Finset.mul_sum]
    simp only [c,mul_assoc]
  have hj (m : ℤ) : Integrable (fun w => g w * heav (w-(v m-s)) * c m) := by
    have h (w : ℝ) : g w * heav (w-(v m-s)) = (Ioi (v m-s)).indicator g w := by
      by_cases h : v m-s < w <;> simp [heav,indicator,sub_pos,h]
    simp_rw [h]
    exact (hi.indicator measurableSet_Ioi).mul_const _
  have hk := integrable_finsetSum T (fun m _ => hj m)
  unfold g at he hj hk
  simp_rw [he]
  refine ⟨(hi.mul_const _).sub hk,?_⟩
  rw [integral_sub (hi.mul_const _) hk,integral_mul_const,integral_finsetSum _ (fun m _ => hj m)]
  simp only [integral_mul_const,jumpLag_heav,c]

variable (L : WordLen H) (r : ℝ)
def testJump (b : ℤ → H) (i : ℤ) (h : H) := K0 L r (b i) h - K0 L r (b (i+1)) h

theorem testJump_zero (b : ℤ → H) (i : ℤ) :
    testJump L r b i (b i) + testJump L r b i (b (i+1)) = 0 := by
  unfold testJump
  rw [K0_symm L r (b (i+1)) (b i)]
  simp only [K0,inv_mul_cancel]
  ring

theorem raw_integral (hd : 0 < d) (hb : Tame b) (hv : Monotone v) (s : ℝ) (i : ℤ) :
    raw L r d v b s i = -(1/2) * psi (v i-s) *
      ∫ w, jumpLag d (v i-s) w * ev (testJump L r b i) (stepP v b s w) := by
  let T := Set.Finite.toFinset (show {m | b m ≠ b (m+1)}.Finite from hb)
  have hT : ∀ m, b m ≠ b (m+1) → m ∈ T := fun m hm => by simp [T,hm]
  let φ := testJump L r b i
  rw [raw,(step_lag_int hd hb hT φ v s (v i-s)).2,
    ← midpoint_eval hb hT φ i (testJump_zero L r b i),Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1
  rw [finsum_eq_sum_of_support_subset _ (s := T)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Hs_mid hd hv]
    unfold K0J φ testJump
    ring
  · exact fun m hm => hT m fun he => hm (by simp [K0J,he])

end Bost.An.Cn
