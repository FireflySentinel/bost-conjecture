import Bost.An.Conn.LagWork

/-! # Quadratic errors from the time window -/
open MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn
variable {d : ℝ} {G : ℝ × ℝ → ℝ}

def CW := Classical.choose exists_psi_bound
theorem CW_one : 1 ≤ CW := (Classical.choose_spec exists_psi_bound).1
theorem CW_nonneg : 0 ≤ CW := zero_le_one.trans CW_one
theorem CW_deriv (x : ℝ) : |deriv psi x| ≤ CW := (Classical.choose_spec exists_psi_bound).2.1 x

theorem derivative_lip {g : ℝ → ℝ} {C : ℝ} (hg : Differentiable ℝ g)
    (hb : ∀ x, |deriv g x| ≤ C) (x y : ℝ) : |g x-g y| ≤ C * |x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hg t) (fun t _ => by rw [Real.norm_eq_abs]; exact hb t) (mem_univ y) (mem_univ x)

theorem psi_lip : ∀ x y, |psi x - psi y| ≤ CW * |x-y| :=
  derivative_lip psi_diff CW_deriv

theorem dpsi_lip : ∀ x y, |deriv psi x - deriv psi y| ≤ CW * |x-y| :=
  derivative_lip ((psi_smooth (n := 2)).deriv' (n := 1) |>.differentiable (by norm_num))
    (Classical.choose_spec exists_psi_bound).2.2.1

theorem psi_sq_diff (u v w : ℝ) :
    |psi u ^ 2 + psi v ^ 2 - (psi w ^ 2 + psi (u+v-w) ^ 2)| ≤ CW * |w-u| * |w-v| := by
  let g := fun x => psi x ^ 2
  have hc : ContDiff ℝ 2 g := (psi_smooth (n := 2)).pow 2
  have hg := hc.differentiable (by norm_num)
  have hl := derivative_lip (hc.deriv' (n := 1) |>.differentiable (by norm_num))
    (C := CW) (Classical.choose_spec exists_psi_bound).2.2.2
  let F := fun t => g t - g (t + (u-w))
  have he (x : ℝ) : HasDerivAt F (deriv g x - deriv g (x + (u-w))) x := by
    have h := (hg (x+(u-w))).hasDerivAt.comp x ((hasDerivAt_id' x).add_const (u-w))
    rw [mul_one] at h
    exact (hg x).hasDerivAt.sub h
  have hb (x : ℝ) : |deriv F x| ≤ CW * |w-u| := by
    rw [(he x).deriv]
    simpa only [show x - (x+(u-w)) = w-u by ring] using hl x (x+(u-w))
  have hh := derivative_lip (fun x => (he x).differentiableAt) hb v w
  unfold F g at hh
  rw [show v + (u-w) = u+v-w by ring, show w + (u-w) = u by ring, abs_sub_comm v w] at hh
  exact (show psi u ^ 2 + psi v ^ 2 - (psi w ^ 2 + psi (u+v-w) ^ 2) =
      psi v ^ 2 - psi (u+v-w) ^ 2 - (psi w ^ 2 - psi u ^ 2) by ring) ▸ hh

theorem psi_symm_err {u v w : ℝ} (hu : |w-u| ≤ d) (hv : |w-v| ≤ d) :
    |psi u * psi v - (psi w ^ 2 + psi (u+v-w) ^ 2) / 2| ≤ 3 * CW ^ 2 * d ^ 2 := by
  have hc := CW_nonneg
  have hd := (abs_nonneg _).trans hu
  have h₁ : |psi u ^ 2 + psi v ^ 2 - (psi w ^ 2 + psi (u+v-w) ^ 2)| ≤ CW*d*d :=
    (psi_sq_diff u v w).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hc) hv (abs_nonneg _) (by positivity))
  have h₂ : |psi u - psi v| ≤ CW * (2*d) := (psi_lip u v).trans
    (mul_le_mul_of_nonneg_left (by linarith [abs_sub_le u w v, abs_sub_comm u w]) hc)
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃
  have h₄ := mul_le_mul_of_nonneg_right (show CW ≤ CW^2 by nlinarith [CW_one]) (sq_nonneg d)
  rw [abs_le] at h₁ ⊢
  constructor <;> nlinarith [sq_nonneg (psi u - psi v),sq_nonneg (CW*d)]

theorem psi_edge_err (u v : ℝ) :
    |deriv psi u * psi v - psi u * deriv psi v| ≤ 2 * CW ^ 2 * |v-u| := by
  have hc := CW_nonneg
  rw [show deriv psi u * psi v - psi u * deriv psi v =
    deriv psi u * (psi v - psi u) + psi u * (deriv psi u - deriv psi v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (CW_deriv u) (psi_lip v u) (abs_nonneg _) hc)
    (mul_le_mul (abs_psi_le u) (dpsi_lip u v) (abs_nonneg _) zero_le_one)).trans ?_
  rw [abs_sub_comm u v]
  nlinarith [mul_le_mul_of_nonneg_right (show CW ≤ CW^2 by nlinarith [CW_one]) (abs_nonneg (v-u))]

theorem supp_integral_bound {g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hs : ∀ x, x ∉ Icc a b → g x = 0) (hb : ∀ x ∈ Icc a b, |g x| ≤ C) :
    |∫ x, g x| ≤ C * (b-a) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, ← Real.norm_eq_abs,
    ← Real.volume_real_Icc_of_le hab]
  exact norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun x hx => by
    rw [Real.norm_eq_abs]
    exact hb x hx

theorem edge_bound (hd : 0 < d) (hG : ∀ z, |G z| ≤ 4) (hi : Integrable (edgeSymm d G)) :
    |∫ z, edgeSymm d G z| ≤ 32 * CW ^ 2 * d ^ 2 := by
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  have hs (u : ℝ) (hu : u ∉ Icc (-(3/4)) (-(1/4))) : (∫ v, edgeSymm d G (u,v)) = 0 := by
    have h : u ∉ Ioo (-(3/4)) (-(1/4)) := fun hx => hu (Ioo_subset_Icc_self hx)
    simp [edgeSymm,psi_zero h,deriv_psi_zero h]
  refine (supp_integral_bound (C := 64 * CW ^ 2 * d ^ 2) (by norm_num) hs ?_).trans (by ring_nf; exact le_rfl)
  intro u _
  have hv (v : ℝ) (h : v ∉ Icc (u-2*d) (u+2*d)) : edgeSymm d G (u,v) = 0 := by
    have hh : 2*d ≤ |v-u| := by
      by_contra! h'
      rw [abs_lt] at h'
      exact h ⟨by linarith [h'.1],by linarith [h'.2]⟩
    simp [edgeSymm,U_supp hd hh]
  refine (supp_integral_bound (C := 16 * CW ^ 2 * d) (by linarith) hv ?_).trans (by ring_nf; exact le_rfl)
  intro v h
  have hvu : |v-u| ≤ 2*d := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  simp only [edgeSymm,abs_mul]
  refine (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (U_abs hd _))
    (hG _) (abs_nonneg _) (abs_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_right ((psi_edge_err u v).trans
    (mul_le_mul_of_nonneg_left hvu (by positivity))) (by norm_num : (0:ℝ) ≤ 4)).trans (by ring_nf; exact le_rfl)

end Bost.An.Cn
