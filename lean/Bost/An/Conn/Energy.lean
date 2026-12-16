import Bost.An.Conn.Naturality

/-! # The terminal contribution to parallel transport -/
open scoped ContDiff
open MeasureTheory
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ}
  (F : SmoothField H) {v : ℤ → ℝ}

theorem sum_dY (hb : Tame b) (hE : ContDiff ℝ ∞ E) (v : ℤ → ℝ) (u : ℝ) (o : F.Lab)
    (T : Finset ℤ) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) :
    ∑ i ∈ T, dY F E v b i u o = -tY F E v b u o := by
  let g := fun w => F.Y (avg E w b u) o
  have hg : Gr.CD 1 g := fun S w =>
    (Y_smooth F hb hE (Gr.contDiff_updateFinset_apply S w) contDiff_const o).of_le (by simp)
  let x := fun t : ℝ => fun j : T => v j + t
  have hx : HasDerivAt x (fun _ => 1) 0 := hasDerivAt_pi.2 fun j =>
    (hasDerivAt_id' (0 : ℝ)).const_add (v j)
  have hw : Function.updateFinset v T (x 0) = v := by simpa [x] using Gr.updateFinset_self T v
  have he (t : ℝ) : g (Function.updateFinset v T (x t)) = F.Y (avg E v b (u-t)) o := by
    have ha : avg E (Function.updateFinset v T (x t)) b u = avg E v b (u-t) := by
      unfold avg
      congr 1
      refine finsum_congr fun i => ?_
      by_cases hi : b i = b (i+1)
      · rw [jmp_eq_zero hi, smul_zero, smul_zero]
      · simp only [Function.updateFinset, hT i hi, dite_true, x]
        rw [show u - (v i+t) = u-t-v i by ring]
    simp only [g,ha]
  have hd := ((hg T v).differentiable one_ne_zero (x 0)).hasFDerivAt.comp_hasDerivAt 0 hx
  have hs : (fun _ : T => (1:ℝ)) = ∑ i : T, Pi.single i 1 := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∑ i ∈ T, dY F E v b i u o =
      deriv (fun t : ℝ => F.Y (avg E v b (u-t)) o) 0 := by
    have hm := hd.deriv
    simp only [Function.comp_def, he] at hm
    rw [hm, hs, map_sum, ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := hg.pd_eq_fderiv le_rfl j.2 v (x 0)
    rw [hw] at hj
    exact ((dY_deriv F hb hE v j u o).deriv).symm.trans hj
  rw [hsum]
  have hy : ContDiff ℝ ∞ (fun t => F.Y (avg E v b t) o) :=
    Y_smooth F hb hE (w := fun _ : ℝ => v) (fun _ => contDiff_const) contDiff_id o
  have h := ((hy.differentiable (by simp)) (u-0)).hasDerivAt
  simpa [Function.comp_def, tY] using (h.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_sub u)).deriv

theorem sum_cen (hb : Tame b) (hE : ContDiff ℝ ∞ E) (v : ℤ → ℝ) (s : ℝ)
    (T : Finset ℤ) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) :
    ∑ i ∈ T, cen F E v b s i = -∑ᶠ o, tY F E v b (s-1/2) o ^ 2 := by
  obtain ⟨S,hS⟩ := Y_labels F hb
  have he (i : ℤ) : cen F E v b s i =
      ∑ o ∈ S, tY F E v b (s-1/2) o * dY F E v b i (s-1/2) o := by
    refine finsum_eq_sum_of_support_subset _ fun o ho => ?_
    by_contra h
    exact ho (mul_eq_zero_of_left (hS o h E v _ i).2.1 _)
  simp_rw [he]
  rw [Finset.sum_comm, finsum_eq_sum_of_support_subset (s := S), ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun o _ => by rw [← Finset.mul_sum, sum_dY F hb hE v _ o T hT]; ring
  · intro o ho
    by_contra h
    exact ho (by dsimp only; rw [(hS o h E v (s-1/2) 0).2.1]; norm_num)

theorem endpoint_energy {a b : ℝ} (hab : a ≤ b) (h₉ : b ≤ a+9)
    {g g' : ℝ → ℝ} (hd : ∀ s, HasDerivAt g (g' s) s) (hc : Continuous g') :
    (g a - g b) ^ 2 ≤ 9 * ∫ t in a..b, (g' t) ^ 2 := by
  let D := g b - g a
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hc.intervalIntegrable a b)
  have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun t => 2 * D * g' t)
    (g := fun t => 9 * (g' t) ^ 2 + D ^ 2 / 9)
    hab (by exact (continuous_const.mul hc).intervalIntegrable _ _)
    (by exact ((continuous_const.mul (hc.pow 2)).add continuous_const).intervalIntegrable _ _)
    (fun t _ => by nlinarith [sq_nonneg (3*g' t-D/3)])
  rw [intervalIntegral.integral_add (f := fun t => 9 * g' t ^ 2) ((continuous_const.mul (hc.pow 2)).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, hi, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at h
  have hh : (b - a) * (D ^ 2 / 9) ≤ 9 * (D ^ 2 / 9) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  unfold D at h hh
  nlinarith

end Bost.An.Cn

namespace Bost.An.Cn
variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ}
  (F : SmoothField H) {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}

def energy (E : ℝ → ℝ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) : ℝ :=
  ∑ᶠ o, tY F E v b (s-1/2) o ^ 2

theorem energy_nonneg (E : ℝ → ℝ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) :
    0 ≤ energy F E v b s := finsum_nonneg fun _ => sq_nonneg _

theorem energy_cont (hb : Tame b) (hE : ContDiff ℝ ∞ E) (v : ℤ → ℝ) :
    Continuous (energy F E v b) := by
  obtain ⟨T,hT⟩ := Y_labels F hb
  have he (s : ℝ) : energy F E v b s = ∑ o ∈ T, tY F E v b (s-1/2) o ^ 2 := by
    refine finsum_eq_sum_of_support_subset _ fun o ho => ?_
    by_contra h
    exact ho (by dsimp only; rw [(hT o h E v (s-1/2) 0).2.1]; norm_num)
  rw [funext he]
  exact continuous_finsetSum _ fun o _ =>
    (tY_smooth F hb hE (w := fun _ : ℝ => v) (fun _ => contDiff_const)
      (contDiff_id.sub contDiff_const) o).continuous.pow _

theorem energy_displacement (hb : Tame b) (hE : ContDiff ℝ ∞ E) (v : ℤ → ℝ) {a c : ℝ}
    (hac : a ≤ c) (h₉ : c ≤ a+9) :
    (∑ᶠ o, (F.Y (avg E v b (a-1/2)) o - F.Y (avg E v b (c-1/2)) o) ^ 2) ≤
      9 * ∫ s in a..c, energy F E v b s := by
  obtain ⟨T,hT⟩ := Y_labels F hb
  have he (s : ℝ) : energy F E v b s = ∑ o ∈ T, tY F E v b (s-1/2) o ^ 2 := by
    refine finsum_eq_sum_of_support_subset _ fun o ho => ?_
    by_contra h
    exact ho (by dsimp only; rw [(hT o h E v (s-1/2) 0).2.1]; norm_num)
  have ht (o : F.Lab) : Continuous fun s => tY F E v b (s-1/2) o :=
    (tY_smooth F hb hE (w := fun _ : ℝ => v) (fun _ => contDiff_const)
      (contDiff_id.sub contDiff_const) o).continuous
  have hy (o : F.Lab) (s : ℝ) : HasDerivAt (fun t => F.Y (avg E v b (t-1/2)) o)
      (tY F E v b (s-1/2) o) s := by
    have h : ContDiff ℝ ∞ (fun t => F.Y (avg E v b t) o) :=
      Y_smooth F hb hE (w := fun _ : ℝ => v) (fun _ => contDiff_const) contDiff_id o
    exact (((h.differentiable (by simp)) (s-1/2)).hasDerivAt).comp_sub_const s (1/2)
  rw [funext he, intervalIntegral.integral_finsetSum (f := fun o s => tY F E v b (s-1/2) o ^ 2)
    (fun o _ => ((ht o).pow 2).intervalIntegrable _ _), Finset.mul_sum, finsum_eq_sum_of_support_subset (s := T)]
  · exact Finset.sum_le_sum fun o _ => endpoint_energy hac h₉ (hy o) (ht o)
  · intro o ho
    by_contra h
    exact ho (by dsimp only; rw [(hT o h E v (a-1/2) 0).1, (hT o h E v (c-1/2) 0).1]; norm_num)

theorem Par.Adm.energy_move (hn : p.Adm n) (hb : Tame b) (v : ℤ → ℝ) {a c : ℝ}
    (hac : a ≤ c) (h₉ : c ≤ a+9) :
    (∑ᶠ o, (p.Yq n v b a o - p.Yq n v b c o) ^ 2) ≤
      9 * ∫ s in a..c, energy p.cF (p.E n (p.lev n)) v b s := by
  simp only [Yq, tP, hb, ite_true]
  exact energy_displacement p.cF hb (hn.E_smooth _) v hac h₉

end Bost.An.Cn
