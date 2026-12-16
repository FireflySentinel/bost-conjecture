import Bost.An.Conn.Energy

/-! # Transport along an ordered path -/
open scoped ContDiff
open MeasureTheory
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ}
  (F : SmoothField H) (K : F.Lab → F.Lab → ℝ)

def work (E : ℝ → ℝ) (d : ℝ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) : ℝ :=
  1/2 * ∫ z, kernel d z * pair K (tY F E v b (s+z.1)) (F.Y (avg E v b (s+z.2)))

theorem sum_lay (hb : Tame b) (hE : ContDiff ℝ ∞ E) (d : ℝ) (v : ℤ → ℝ) (s : ℝ)
    (T : Finset ℤ) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) :
    ∑ i ∈ T, lay F K E d v b s i = work F K E d v b s := by
  obtain ⟨S,hS⟩ := Y_labels F hb
  have hi (i : ℤ) : Integrable (fun z => kernel d z * layF F K E b s i v z) :=
    kernel_integrable d (layF_smooth F K hb hE (w := fun _ : ℝ × ℝ => v)
      (fun _ => contDiff_const) contDiff_const i contDiff_id).continuous
  have he (z : ℝ × ℝ) : (∑ i ∈ T, layF F K E b s i v z) =
      -pair K (tY F E v b (s+z.1)) (F.Y (avg E v b (s+z.2))) := by
    have hy : ∀ o ∉ S, F.Y (avg E v b (s+z.2)) o = 0 := fun o ho => (hS o ho _ _ _ 0).1
    have hl (i : ℤ) : layF F K E b s i v z =
        ∑ o ∈ S, ∑ a ∈ S, K o a * dY F E v b i (s+z.1) o * F.Y (avg E v b (s+z.2)) a :=
      pair_fin K _ _ S (fun o ho => (hS o ho _ _ _ i).2.2.1) hy
    simp_rw [hl]
    rw [Finset.sum_comm, pair_fin K _ _ S (fun o ho => (hS o ho _ _ _ 0).2.1) hy,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_dY F hb hE v _ o T hT, mul_neg, neg_mul]
  change (∑ i ∈ T, -(1/2) * (∫ z, kernel d z * layF F K E b s i v z)) = _
  rw [← Finset.mul_sum, ← integral_finsetSum T (fun i _ => hi i)]
  simp_rw [← Finset.mul_sum, he, mul_neg, integral_neg, neg_mul_neg]
  rfl

namespace Par
variable {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}

/-- The velocity contribution before the centre energy is added. -/
def lagWork (p : Par L f) (n : ℕ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) : ℝ :=
  (∑ᶠ i, raw L p.R (p.dl n 0) v b s i) +
    ∑ k ∈ Finset.range (p.lev n), work (p.chan k).toSmoothField (p.chan k).K (p.E n k)
      (p.dl n (k+1)) v b s

namespace Adm
theorem theta_eq (hn : p.Adm n) (hb : Tame b) (v : ℤ → ℝ) (s : ℝ) :
    hn.conn.theta v b s = -((n:ℝ) * p.lagWork n v b s) -
      (n:ℝ) ^ (9/8 : ℝ) * energy p.cF (p.E n (p.lev n)) v b s := by
  classical
  let T := Set.Finite.toFinset (show {m | b m ≠ b (m+1)}.Finite from hb)
  have hT (i : ℤ) (h : b i ≠ b (i+1)) : i ∈ T := by rw [Set.Finite.mem_toFinset]; exact h
  have hco : (Function.support (p.co n v b s)) ⊆ (T : Set ℤ) :=
    fun i hi => hT i fun h => hi (p.co_jump n v b s i h)
  have hra : (Function.support (raw L p.R (p.dl n 0) v b s)) ⊆ (T : Set ℤ) := by
    intro i hi
    refine hT i fun h => hi ?_
    unfold raw
    rw [finsum_eq_zero_of_forall_eq_zero, mul_zero]
    intro m
    unfold K0J
    rw [h, sub_self, zero_mul]
  change -(∑ᶠ i, p.co n v b s i) = _
  rw [finsum_eq_sum_of_support_subset _ hco, lagWork, finsum_eq_sum_of_support_subset _ hra]
  simp only [co, hb, ite_true, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_cen _ hb (hn.E_smooth _) v s T hT]
  rw [Finset.sum_comm (s := T) (t := Finset.range _)]
  simp_rw [fun j => sum_lay (p.chan j).toSmoothField (p.chan j).K hb (hn.E_smooth j)
    (p.dl n (j+1)) v s T hT]
  unfold energy
  ring

theorem theta_cont (hn : p.Adm n) (hb : Tame b) (v : ℤ → ℝ) :
    Continuous (hn.conn.theta v b) := by
  classical
  let T := Set.Finite.toFinset (show {m | b m ≠ b (m+1)}.Finite from hb)
  have he (s : ℝ) : hn.conn.theta v b s = -∑ i ∈ T, p.co n v b s i := by
    unfold Conn.theta
    congr 1
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact fun h => hi (p.co_jump n v b s i h)
  rw [funext he]
  exact (continuous_finsetSum T fun i _ => (hn.co_smooth hb (w := fun _ : ℝ => v)
    (fun _ => contDiff_const) contDiff_id i).continuous).neg

theorem transport_move_of_work (hn : p.Adm n) (hb : Tame b) (v : ℤ → ℝ) {a c γ : ℝ}
    (hγ : 0 ≤ γ) (hac : a ≤ c) (h₉ : c ≤ a+9)
    (hw : ∀ t ∈ Set.Icc a c, -(γ / 90) ≤ p.lagWork n v b t) :
    (∫ s in a..c, hn.conn.theta v b s) ≤ γ * n / 10 -
      1/9 * (n:ℝ) ^ (9/8 : ℝ) * ∑ᶠ o, (p.Yq n v b a o - p.Yq n v b c o) ^ 2 := by
  let D := (n:ℝ) ^ (9/8 : ℝ)
  let e := energy p.cF (p.E n (p.lev n)) v b
  have hD : 0 ≤ D := by unfold D; positivity
  have he : Continuous e := energy_cont p.cF hb (hn.E_smooth _) v
  have h := intervalIntegral.integral_mono_on (μ := volume) (g := fun t => γ*n/90 - D * e t)
    hac ((hn.theta_cont hb v).intervalIntegrable _ _)
    ((continuous_const.sub (continuous_const.mul he)).intervalIntegrable _ _)
    (fun t ht => by
      rw [hn.theta_eq hb]
      refine sub_le_sub ?_ (le_refl _); nlinarith [mul_le_mul_of_nonneg_left (hw t ht) (Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (show IntervalIntegrable (fun t => D * e t) volume a c from
      (continuous_const.mul he).intervalIntegrable _ _), intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul] at h
  apply h.trans
  refine sub_le_sub ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_right (show c-a ≤ 9 by linarith)
      (by positivity : 0 ≤ γ*(n:ℝ)/90)]
  · have hm := hn.energy_move hb v hac h₉
    change _ ≤ 9 * ∫ s in a..c, e s at hm
    change 1/9 * D * _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hm hD]

end Adm
end Par
end Bost.An.Cn
