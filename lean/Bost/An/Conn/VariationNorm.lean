import Bost.An.Conn.Abel

/-! # Bounds for the total variations of the raw profiles -/
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn.Var
variable {d s C : ℝ} {g : ℝ → ℝ}

def CR := Classical.choose exists_rho_bound
theorem CR_one : 1 ≤ CR := (Classical.choose_spec exists_rho_bound).1
theorem CR_abs (x : ℝ) : |rho x| ≤ CR := (Classical.choose_spec exists_rho_bound).2.1 x
theorem CR_deriv (x : ℝ) : |deriv rho x| ≤ CR := (Classical.choose_spec exists_rho_bound).2.2 x

structure Window (s C : ℝ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 g
  supp : ∀ w, w ∉ Icc (s-1) s → g w = 0
  val : ∀ w, |g w| ≤ C
  der : ∀ w, |deriv g w| ≤ C

theorem Window.compact (h : Window s C g) : HasCompactSupport g :=
  HasCompactSupport.intro isCompact_Icc h.supp

theorem Window.variation (h : Window s C g) : (∫ w, |deriv g w|) ≤ C := by
  have hs (w : ℝ) (hw : w ∉ Icc (s-1) s) : |deriv g w| = 0 := by
    have he : g =ᶠ[𝓝 w] fun _ => (0:ℝ) :=
      Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds hw) fun x hx => h.supp x hx
    rw [he.deriv_eq,deriv_const,abs_zero]
  simpa only [sub_sub_cancel,mul_one] using
    (le_abs_self _).trans (supp_integral_bound (by linarith) hs
      (fun w _ => by rw [abs_abs]; exact h.der w))

theorem shift_deriv {g : ℝ → ℝ} (hg : Differentiable ℝ g) (s w : ℝ) :
    deriv (fun t => g (t-s)) w = deriv g (w-s) := by
  have h := ((hg (w-s)).hasDerivAt.comp w ((hasDerivAt_id' w).sub_const s)).deriv
  rw [mul_one] at h
  exact h

theorem window_psi (s : ℝ) : Window s CW (fun w => psi (w-s)) where
  smooth := psi_smooth.comp (contDiff_id.sub contDiff_const)
  supp := fun w hw => psi_zero fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩
  val := fun w => (abs_psi_le _).trans CW_one
  der := fun w => by rw [shift_deriv psi_diff]; exact CW_deriv _

theorem window_deriv (s : ℝ) : Window s CW (fun w => deriv psi (w-s)) where
  smooth := ((psi_smooth (n := 2)).deriv' (n := 1)).comp (contDiff_id.sub contDiff_const)
  supp := fun w hw => deriv_psi_zero fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩
  val := fun w => CW_deriv _
  der := fun w => by
    rw [shift_deriv (((psi_smooth (n := 2)).deriv' (n := 1)).differentiable one_ne_zero)]
    exact (Classical.choose_spec exists_psi_bound).2.2.1 _

theorem rhoD_abs (hd : 0 < d) (x w : ℝ) : |rhoD d (x,w)| ≤ d⁻¹ * CR := by
  rw [rhoD,abs_mul,abs_of_pos (inv_pos.mpr hd)]
  exact mul_le_mul_of_nonneg_left (CR_abs _) (by positivity)

theorem rhoD_deriv (hd : 0 < d) (x w : ℝ) :
    |deriv (fun u => rhoD d (x,u)) w| ≤ (d⁻¹)^2 * CR := by
  have hh := ((((rho_smooth (n := 1)).differentiable one_ne_zero ((w-x)/d)).hasDerivAt.comp w
    (((hasDerivAt_id' w).sub_const x).div_const d)).const_mul d⁻¹).deriv
  change deriv (fun u => rhoD d (x,u)) w = _ at hh
  rw [hh,abs_mul,abs_mul,one_div,abs_of_pos (inv_pos.mpr hd)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (CR_deriv _) (by positivity : 0 ≤ d⁻¹))
    (by positivity : 0 ≤ d⁻¹)).trans (le_of_eq (by ring))

theorem window_rho (hd : 0 < d) (hd' : d ≤ 1) (s x : ℝ) :
    Window s (2*CW*CR*(d⁻¹)^2) (fun w => psi (w-s) * rhoD d (x,w)) := by
  have hg := window_psi s
  have hr : ContDiff ℝ 1 (fun w => rhoD d (x,w)) :=
    contDiff_const.mul (rho_smooth.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hw := CW_nonneg
  have hc := zero_le_one.trans CR_one
  have h₁ : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr hd'
  have he (w : ℝ) : |rhoD d (x,w)| ≤ (d⁻¹)^2 * CR := (rhoD_abs hd x w).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) hc)
  refine ⟨hg.smooth.mul hr,fun w h => by rw [hg.supp w h,zero_mul],fun w => ?_,fun w => ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (hg.val _) (he w) (abs_nonneg _) hw).trans (by
      nlinarith [mul_nonneg (mul_nonneg hw hc) (sq_nonneg d⁻¹)])
  · have hh := (((hg.smooth.differentiable one_ne_zero w).hasDerivAt).mul
      ((hr.differentiable one_ne_zero w).hasDerivAt)).deriv
    simp only [Pi.mul_def] at hh
    rw [hh]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (hg.der _) (he w) (abs_nonneg _) hw)
      (mul_le_mul (hg.val _) (rhoD_deriv hd x w) (abs_nonneg _) hw)).trans (le_of_eq (by ring))

def lagged (d x : ℝ) (g : ℝ → ℝ) (w : ℝ) := g w * lag ((w-x)/d)

theorem Window.lag_smooth (h : Window s C g) (d x : ℝ) : ContDiff ℝ 1 (lagged d x g) :=
  h.smooth.mul (Cn.lag_smooth.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem Window.lag_variation (h : Window s C g) (hd : 0 < d) (x : ℝ) :
    (∫ w, |deriv (lagged d x g) w|) ≤ 3*C := by
  have hC := (abs_nonneg _).trans (h.val 0)
  have hh (w : ℝ) : |deriv (lagged d x g) w| ≤ |deriv g w| + 2*C*rhoD d (x,w) := by
    have he := (((h.smooth.differentiable one_ne_zero w).hasDerivAt).mul
      ((lag_hasDerivAt _).comp w (((hasDerivAt_id' w).sub_const x).div_const d))).deriv
    change deriv (lagged d x g) w = _ at he
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_lag_le _)
    · simp only [rhoD,abs_mul,abs_of_nonneg (rho_nonneg _),one_div,abs_of_pos (inv_pos.mpr hd),
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact (mul_le_mul_of_nonneg_right (h.val w) (by have := rho_nonneg ((w-x)/d); positivity :
        0 ≤ 2 * rho ((w-x)/d) * d⁻¹)).trans (le_of_eq (by ring))
  have hs : HasCompactSupport (lagged d x g) := h.compact.mul_right
  have hi : Integrable (deriv g) :=
    (h.smooth.continuous_deriv le_rfl).integrable_of_hasCompactSupport h.compact.deriv
  have hk : Integrable (deriv (lagged d x g)) :=
    ((h.lag_smooth d x).continuous_deriv le_rfl).integrable_of_hasCompactSupport hs.deriv
  refine (integral_mono hk.abs (hi.abs.add ((rhoD_integrable hd x).const_mul (2*C))) hh).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi.abs ((rhoD_integrable hd x).const_mul _),integral_const_mul,rhoD_int hd]
  linarith [h.variation]

variable {H : Type} [Group H] {b : ℤ → H} {v : Path} {T : Finset ℤ} {φ : H → ℝ}
def row (d : ℝ) (T : Finset ℤ) (b : ℤ → H) (φ : H → ℝ) (g : ℝ → ℝ) (v : Path) (i : ℤ) :=
  ∑ m ∈ T, g (v m) * Us d ((m-i).sign : ℝ) (v m - v i) * (φ (b m) - φ (b (m+1)))

theorem row_bound (hd : 0 < d) (hb : Tame b) (hv : Monotone v)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (hp : ∀ x, |φ x| ≤ 1) (hg : Window s C g) (i : ℤ) :
    |row d T b φ g v i| ≤ 10*C := by
  have he : row d T b φ g v i =
      (∑ m ∈ T, (m-i).sign * g (v m) * (φ (b m)-φ (b (m+1)))) -
        jumps T b φ (lagged d (v i) g) v := by
    rw [row,jumps,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by unfold lagged Us; ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (jumps_sign_bound hb hv hT hp hg.smooth hg.compact i)
    (jumps_bound hb hv hT hp (hg.lag_smooth _ _) hg.compact.mul_right)).trans
    (by linarith [hg.variation,hg.lag_variation hd (v i)]))

end Bost.An.Cn.Var
