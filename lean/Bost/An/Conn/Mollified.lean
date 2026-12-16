import Bost.An.Conn.Diagonal
import Bost.An.Conn.Concentration

/-! # Probability averages and pairings for the lag estimate -/
open MeasureTheory Set Filter
noncomputable section
namespace Bost.An.Cn
variable {d : ℝ}

def moll (d w : ℝ) := (volume : Measure ℝ).withDensity (fun u => ENNReal.ofReal (mo d (w-u)))

theorem moll_prob (hd : 0 < d) (w : ℝ) : IsProbabilityMeasure (moll d w) := by
  have hi : Integrable (fun u => mo d (w-u)) := (mo_integrable hd).comp_sub_left w
  constructor
  unfold moll
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => mo_nonneg hd _),
    integral_sub_left_eq_self (mo d) volume w,mo_int hd,ENNReal.ofReal_one]

theorem moll_integral (hd : 0 < d) (w : ℝ) (G : ℝ → ℝ) :
    (∫ u, G u ∂moll d w) = cv d G w := by
  unfold moll
  have hm : Measurable (fun u => ENNReal.ofReal (mo d (w-u))) :=
    ((mo_cont d).comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),cv_eq]
  simp only [ENNReal.toReal_ofReal (mo_nonneg hd _),smul_eq_mul]

theorem moll_avg {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ} {a : ℝ} (hd : 0 < d)
    (hb : Tame b) (hE : Dist E a) (v : ℤ → ℝ) (s w : ℝ) (h : H) :
    avg (cv d E) v b (s+w) h = ∫ u, avg E v b (s+u) h ∂moll d w := by
  classical
  let g := fun x : H => if h = x then (1:ℝ) else 0
  have he (P : H →₀ ℝ) : ev g P = P h := by
    rw [ev_apply]
    simp [Finsupp.sum,g,Finset.sum_ite_eq,Finsupp.mem_support_iff]
    exact Eq.symm
  rw [moll_integral hd,← he,ev_avg_cv hb hE hd]
  unfold cv
  simp_rw [he,add_sub_assoc]

variable {Λ : Type} (K : Λ → Λ → ℝ) (Y : ℝ → Λ → ℝ) {T : Finset Λ}

theorem moll_pair (hd : 0 < d) (w : ℝ) (hs : ∀ u o, o ∉ T → Y u o = 0)
    (hm : ∀ o, Measurable fun u => Y u o) (hb : ∀ u o, |Y u o| ≤ 2) :
    (∫ z, mix d z w * pair K (Y z.1) (Y z.2)) =
      pair K (fun o => ∫ u, Y u o ∂moll d w) (fun o => ∫ u, Y u o ∂moll d w) := by
  let g := fun o u => mo d (w-u) * Y u o
  have hi (o : Λ) : Integrable (g o) :=
    ((mo_integrable hd).comp_sub_left w).mul_bdd (c := 2) (hm o).aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hb u o)
  have hf (o : Λ) : (∫ u, Y u o ∂moll d w) = ∫ u, g o u := by
    rw [moll_integral hd,cv_eq]
  have ht : ∀ o ∉ T, (∫ u, Y u o ∂moll d w) = 0 := by
    intro o ho
    simp [fun u => hs u o ho]
  have he (z : ℝ × ℝ) : mix d z w * pair K (Y z.1) (Y z.2) =
      ∑ i ∈ T, ∑ j ∈ T, K i j * (g i z.1 * g j z.2) := by
    rw [pair_fin K _ _ T (hs _) (hs _),Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold mix g; ring
  have hij (i j : Λ) : Integrable (fun z : ℝ × ℝ => K i j * (g i z.1 * g j z.2))
      (volume.prod volume) := ((hi i).mul_prod (hi j)).const_mul _
  rw [pair_fin K _ _ T ht ht,Measure.volume_eq_prod]
  simp_rw [he,hf]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hij i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hij i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,integral_prod_mul,mul_assoc]

end Bost.An.Cn
