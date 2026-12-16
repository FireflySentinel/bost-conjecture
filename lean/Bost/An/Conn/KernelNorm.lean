import Bost.An.Conn.Columns

/-! # Hilbert-Schmidt norm of a lag kernel -/
open MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn.Fisher

theorem kernel_sq {d : ℝ} (hd : 0 < d) :
    Integrable (fun z => kernel d z ^ 2) ∧ ∫ z, kernel d z ^ 2 ≤ 4 * d := by
  simp_rw [sq]
  have hi : Integrable (fun z => kernel d z * kernel d z) := by
    have hk : Integrable (kernel d) := by simpa using
      (kernel_integrable d (continuous_const (y := (1:ℝ))))
    refine (hk.norm.const_mul (2:ℝ)).mono' ((kernel_meas d).mul (kernel_meas d)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (kernel_bound d z) (norm_nonneg _)
  refine ⟨hi,(le_abs_self _).trans ?_⟩
  refine (Var.kernel_box_bound hd hi (fun z => by simpa using kernel_bound d z)
    (by norm_num : -(3/4:ℝ) ≤ -(1/4)) (fun z hz => by
      rw [kernel_zero d z (fun h => hz h.2),zero_mul])
    (fun w => w - 2*d) (fun w => w + 2*d) (fun w => by linarith)
    (D := 4*d) (fun w => by linarith) ?_).trans (le_of_eq (by ring))
  intro z hz
  have h : 2*d ≤ |z.2-z.1| := by
    by_contra! he
    rw [abs_lt] at he
    exact hz ⟨by linarith [he.2],by linarith [he.1]⟩
  simp [kernel,U_supp hd h]

variable {H : Type} [Group H] {L : WordLen H} {r r' ε a B : ℝ}
  (A : SpatialChannel L r r' ε a B) (T : Finset A.Lab) {b : ℤ → H} {v : ℤ → ℝ}
  {E : ℝ → ℝ} {d : ℝ}

def ker (E : ℝ → ℝ) (b : ℤ → H) (v : ℤ → ℝ) (d w s : ℝ)
    (z : (T × ℝ) × (T × ℝ)) : ℝ :=
  w * kernel d ((z.1.2,z.2.2) - (s,s)) * A.K z.1.1 z.2.1 *
    √(A.Y (avg E v b z.1.2) z.1.1) * √(A.Y (avg E v b z.2.2) z.2.1)

theorem mass {P : H →₀ ℝ} (hp : IsProb P) (ht : ∀ o ∉ T, A.Y P o = 0) :
    ∑ o : T, A.Y P o ≤ 2 := by
  rw [Finset.sum_coe_sort T (A.Y P)]
  have h := A.mass P hp
  rw [finsum_eq_sum_of_support_subset _ (s := T)] at h
  · exact h
  · exact fun o ho => Classical.byContradiction fun hx => ho (ht o hx)

theorem ker_sq (hp : ∀ u, IsProb (avg E v b u))
    (ht : ∀ o ∉ T, ∀ u, A.Y (avg E v b u) o = 0) (d w s : ℝ) (x : ℝ × ℝ) :
    ∑ o : T × T, ker A T E b v d w s (Sheet.emb o x)^2 ≤
      (4*w^2) * kernel d (x - (s,s)) ^ 2 := by
  let P := fun u => avg E v b u
  have h (u : ℝ) := mass A T (hp u) (fun o ho => ht o ho u)
  have hh := mul_le_mul (h x.1) (h x.2) (Finset.sum_nonneg fun o _ => A.nonneg _ (hp x.2) o)
    (by norm_num)
  let q := w * kernel d (x-(s,s))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (sq_nonneg q)).trans (le_of_eq ?_))
  · rw [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    change (q * A.K i j * √(A.Y (P x.1) i) * √(A.Y (P x.2) j))^2 ≤ _
    unfold P
    simp only [mul_pow,Real.sq_sqrt (A.nonneg _ (hp x.1) i),Real.sq_sqrt (A.nonneg _ (hp x.2) j)]
    have hk : A.K i j ^ 2 ≤ 1 := by simpa using sq_le_sq.mpr ((A.K_abs i j).trans (le_abs_self 1))
    have hl := mul_le_mul_of_nonneg_right hk (mul_nonneg
      (mul_nonneg (sq_nonneg q) (A.nonneg _ (hp x.1) i)) (A.nonneg _ (hp x.2) j))
    convert hl using 1 <;> ring
  · unfold q; ring

variable [MeasurableSpace A.Lab] [MeasurableSingletonClass A.Lab]

theorem ker_norm (hd : 0 < d) (hb : Tame b) (hc : ContDiff ℝ ∞ E) (hp : ∀ u, IsProb (avg E v b u))
    (ht : ∀ o ∉ T, ∀ u, A.Y (avg E v b u) o = 0) (w s : ℝ) :
    MemLp (ker A T E b v d w s) 2 ((Sheet.vol T).prod (Sheet.vol T)) ∧
    ∫ z, ker A T E b v d w s z ^ 2 ∂(Sheet.vol T).prod (Sheet.vol T) ≤ 16*w^2*d := by
  rw [Sheet.vol_prod]
  have hm (o : T × T) : Measurable fun x => ker A T E b v d w s (Sheet.emb o x) := by
    have hy (i : T) := (Y_smooth A.toSmoothField hb hc (w := fun _ : ℝ => v)
      (fun _ => contDiff_const) contDiff_id i).continuous.measurable.sqrt
    exact ((((measurable_const (a := w)).mul ((kernel_meas d).comp
      (measurable_id.sub (measurable_const (a := (s,s)))))).mul (measurable_const (a := A.K o.1 o.2))).mul
      ((hy o.1).comp measurable_fst)).mul ((hy o.2).comp measurable_snd)
  have hi : Integrable (fun x : ℝ × ℝ => 4*w^2 * kernel d (x-(s,s)) ^ 2) :=
    ((kernel_sq hd).1.comp_add_right (-(s,s))).const_mul _
  obtain ⟨h,he⟩ := Sheet.norm Sheet.em (g := ker A T E b v d w s) hm hi (ker_sq A T hp ht d w s)
  refine ⟨h,he.trans ?_⟩
  simp only [sub_eq_add_neg,integral_const_mul]
  rw [integral_add_right_eq_self (fun z => kernel d z ^ 2)]
  exact (mul_le_mul_of_nonneg_left (kernel_sq hd).2 (by positivity : 0 ≤ 4*w^2)).trans
    (le_of_eq (by ring))

end Bost.An.Cn.Fisher
