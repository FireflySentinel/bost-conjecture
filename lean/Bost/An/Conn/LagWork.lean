import Bost.An.Conn.Transport

/-! # Integration by parts in the first time variable of the lag form -/
open MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn
variable {d : ℝ} {G D : ℝ × ℝ → ℝ}

def cross (d : ℝ) (G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  d⁻¹ * rho ((z.2-z.1)/d) * (psi z.1 * psi z.2 * G z)

def edge (d : ℝ) (G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  deriv psi z.1 * psi z.2 * U d (z.2-z.1) * G z

theorem cross_int (d : ℝ) (hG : Continuous G) : Integrable (cross d G) := by
  have he : Continuous (cross d G) := by unfold cross; fun_prop
  apply he.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact box_compact
  intro z hz
  by_contra hn
  exact hz (by rw [cross, psibox_zero z hn, zero_mul, mul_zero])

theorem edge_int (hd : 0 < d) (hG : Continuous G) : Integrable (edge d G) := by
  let Q : ℝ × ℝ → ℝ := fun z => deriv psi z.1 * psi z.2 * G z
  have hc : Continuous Q := ((deriv_psi_cont.comp continuous_fst).mul (psi_cont.comp continuous_snd)).mul hG
  have hi : Integrable Q := by
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact box_compact
    intro z hz
    exact ⟨Ioo_subset_Icc_self (Classical.byContradiction fun h => hz
      (by unfold Q; rw [deriv_psi_zero h, zero_mul, zero_mul])),
      Ioo_subset_Icc_self (Classical.byContradiction fun h => hz
        (by unfold Q; rw [psi_zero h, mul_zero, zero_mul]))⟩
  apply hi.mono
  · exact ((((deriv_psi_cont.measurable.comp measurable_fst).mul
      (psi_cont.measurable.comp measurable_snd)).mul
        ((U_meas d).comp (measurable_snd.sub measurable_fst))).mul hG.measurable).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  rw [show edge d G z = Q z * U d (z.2-z.1) by unfold edge Q; ring, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact U_abs hd _)

theorem smooth_work (hd : 0 < d) (hG : Continuous G) (hD : Continuous D)
    (he : ∀ u w, HasDerivAt (fun x => G (x,w)) (D (u,w)) u) :
    1/2 * (∫ z, kernel d z * D z) =
      (∫ w, psi w ^ 2 * G (w,w)) - (∫ z, cross d G z) - 1/2 * ∫ z, edge d G z := by
  let A := fun z => kernel d z * D z
  have hi : Integrable (fun z => A z + edge d G z) := (kernel_integrable d hD).add (edge_int hd hG)
  have hc := cross_int d hG
  have hh (w : ℝ) : (∫ u, A (u,w) + edge d G (u,w)) =
      2 * (psi w ^ 2 * G (w,w)) - 2 * ∫ u, cross d G (u,w) := by
    let g : ℝ → ℝ := fun u => psi u * psi w * G (u,w)
    have hg : ContDiff ℝ 1 g := by
      have hs : ContDiff ℝ 1 (fun x => G (x,w)) :=
        contDiff_one_iff_deriv.mpr ⟨fun x => (he x w).differentiableAt, by
          rw [show deriv (fun x => G (x,w)) = fun x => D (x,w) from funext fun x => (he x w).deriv]
          fun_prop⟩
      exact (psi_smooth.mul contDiff_const).mul hs
    have hs : HasCompactSupport g := psi_supp.mul_right.mul_right
    rw [show psi w ^ 2 * G (w,w) = g w by simp [g,sq]]
    refine Eq.trans ?_ (U_ibp hd hg hs w)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hh := (((psi_diff x).hasDerivAt.mul_const (psi w)).mul (he x w)).deriv
    unfold A kernel edge
    change _ = U d (w-x) * deriv g x
    change deriv g x = _ at hh
    rw [hh]
    dsimp only
    ring
  have hi' : Integrable (fun w => psi w ^ 2 * G (w,w)) :=
    (by fun_prop : Continuous (fun w => psi w ^ 2 * G (w,w))).integrable_of_hasCompactSupport
      (by simp only [sq]; exact psi_supp.mul_right.mul_right)
  have heq : (∫ z, A z + edge d G z) =
      2 * (∫ w, psi w ^ 2 * G (w,w)) - 2 * ∫ z, cross d G z := by
    rw [Measure.volume_eq_prod] at hi hc ⊢
    rw [integral_prod_symm _ hi, integral_prod_symm _ hc, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi'.const_mul _) (hc.integral_prod_right.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall hh)
  unfold A at heq
  rw [integral_add (kernel_integrable d hD) (edge_int hd hG)] at heq
  linarith

/-- Symmetric form of the error from differentiating the window. -/
def edgeSymm (d : ℝ) (G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  (deriv psi z.1 * psi z.2 - psi z.1 * deriv psi z.2) * U d (z.2-z.1) * G z

theorem edge_symm (hd : 0 < d) (hG : Continuous G) (hs : ∀ p, G p.swap = G p) :
    Integrable (edgeSymm d G) ∧ (∫ z, edgeSymm d G z) = 2 * ∫ z, edge d G z := by
  have he : edgeSymm d G = fun z => edge d G z + edge d G z.swap := by
    funext z
    unfold edgeSymm edge
    rw [hs, Prod.fst_swap, Prod.snd_swap, ← neg_sub z.2 z.1, U_odd]
    ring
  have hi := edge_int hd hG
  rw [he, Measure.volume_eq_prod] at *
  refine ⟨hi.add hi.swap, ?_⟩
  have hj : Integrable (fun z => edge d G z.swap) ((volume : Measure ℝ).prod volume) := hi.swap
  rw [integral_add hi hj, integral_prod_swap (edge d G), two_mul]

variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ}
  (F : SmoothField H) (K : F.Lab → F.Lab → ℝ)

def pairing (E : ℝ → ℝ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (z : ℝ × ℝ) :=
  pair K (F.Y (avg E v b (s+z.1))) (F.Y (avg E v b (s+z.2)))

theorem work_ibp (hd : 0 < d) (hb : Tame b) (hE : ContDiff ℝ ∞ E)
    (hK : ∀ i j, K i j = K j i) (v : ℤ → ℝ) (s : ℝ) :
    let G := pairing F K E v b s
    work F K E d v b s = (∫ w, psi w ^ 2 * G (w,w)) - (∫ z, cross d G z)
      - 1/4 * ∫ z, edgeSymm d G z := by
  intro G
  let D := fun z : ℝ × ℝ => pair K (tY F E v b (s+z.1)) (F.Y (avg E v b (s+z.2)))
  obtain ⟨T,hT⟩ := Y_labels F hb
  have h₀ (z : ℝ × ℝ) : G z = ∑ o ∈ T, ∑ a ∈ T,
      K o a * F.Y (avg E v b (s+z.1)) o * F.Y (avg E v b (s+z.2)) a :=
    pair_fin K _ _ T (fun o ho => (hT o ho _ _ _ 0).1) (fun a ha => (hT a ha _ _ _ 0).1)
  have h₁ (z : ℝ × ℝ) : D z = ∑ o ∈ T, ∑ a ∈ T,
      K o a * tY F E v b (s+z.1) o * F.Y (avg E v b (s+z.2)) a :=
    pair_fin K _ _ T (fun o ho => (hT o ho _ _ _ 0).2.1) (fun a ha => (hT a ha _ _ _ 0).1)
  have hw : ∀ i, ContDiff ℝ ∞ fun _ : ℝ × ℝ => v i := fun i => contDiff_const
  have hG : Continuous G := by
    rw [funext h₀]
    exact continuous_finsetSum _ fun o _ => continuous_finsetSum _ fun a _ =>
      (continuous_const.mul (Y_smooth F hb hE (w := fun _ => v) hw
        (contDiff_const.add contDiff_fst) o).continuous).mul
        (Y_smooth F hb hE (w := fun _ => v) hw (contDiff_const.add contDiff_snd) a).continuous
  have hD : Continuous D := by
    rw [funext h₁]
    exact continuous_finsetSum _ fun o _ => continuous_finsetSum _ fun a _ =>
      (continuous_const.mul (tY_smooth F hb hE (w := fun _ => v) hw
        (contDiff_const.add contDiff_fst) o).continuous).mul
        (Y_smooth F hb hE (w := fun _ => v) hw (contDiff_const.add contDiff_snd) a).continuous
  have hs (z : ℝ × ℝ) : G z.swap = G z := by
    rw [h₀,h₀,Finset.sum_comm]
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun a _ => by
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [hK a o]
      ring
  have he (u w : ℝ) : HasDerivAt (fun x => G (x,w)) (D (u,w)) u := by
    simp only [h₀,h₁]
    refine HasDerivAt.fun_sum fun o _ => HasDerivAt.fun_sum fun a _ => ?_
    have hy : HasDerivAt (fun t => F.Y (avg E v b t) o) (tY F E v b (s+u) o) (s+u) :=
      ((Y_smooth F hb hE (w := fun _ : ℝ => v) (fun _ => contDiff_const) contDiff_id o).differentiable
        (by simp) _).hasDerivAt
    have hz := hy.comp u ((hasDerivAt_id' u).const_add s)
    rw [mul_one] at hz
    exact (hz.const_mul (K o a)).mul_const _
  rw [(edge_symm hd hG hs).2]
  exact (smooth_work hd hG hD he).trans (by ring)

end Bost.An.Cn
