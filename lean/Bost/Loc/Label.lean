import Bost.Loc.Simplex

/-!
# Thresholds on the simplex and locally constant labels

For points of the simplex with at most `m` vertices we use `m + 1` disjoint windows
`(c_k - w, c_k + w)`, `k ≤ m`. The function `gap k` measures the distance of the coordinates of `x`
to the centre `c_k`, cut at `w`; for each `x` one of the windows contains no coordinate of `x`.
-/

open scoped BigOperators unitInterval Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Bost

universe u

variable {G : Type u} [Group G]

/-- Half the width of the windows. -/
def winW (m : ℕ) : ℝ := 1 / (2 * (m + 1) ^ 2)

/-- The centres of the windows. -/
def winC (m : ℕ) (k : ℕ) : ℝ := (2 * k + 1) * winW m

theorem winW_pos (m : ℕ) : 0 < winW m := by unfold winW; positivity

theorem winW_le_winC (m k : ℕ) : winW m ≤ winC m k := by
  unfold winC
  nlinarith [winW_pos m, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (winW_pos m).le]

theorem winC_add_lt (m k : ℕ) (hk : k ≤ m) : winC m k + winW m / 2 < 1 / (m + 1) := by
  have h1 : (k : ℝ) ≤ m := by exact_mod_cast hk
  have h2 : (0 : ℝ) < m + 1 := by positivity
  have h3 : 1 / ((m : ℝ) + 1) = (2 * (m + 1)) * winW m := by unfold winW; field_simp
  rw [h3, winC]
  nlinarith [winW_pos m, mul_nonneg (sub_nonneg.2 h1) (winW_pos m).le]

/-- The distance of the coordinates of `x` to the centre of the `k`-th window, cut at `winW m`. -/
def gap (m k : ℕ) (x : EFin G) : ℝ := min (winW m) (⨅ h : G, |x.1 h - winC m k|)

theorem gap_le (m k : ℕ) (x : EFin G) : gap m k x ≤ winW m := min_le_left _ _

theorem gap_bdd (m k : ℕ) (x : EFin G) : BddBelow (Set.range fun h : G => |x.1 h - winC m k|) :=
  ⟨0, by rintro _ ⟨h, rfl⟩; exact abs_nonneg _⟩

theorem gap_nonneg (m k : ℕ) (x : EFin G) : 0 ≤ gap m k x :=
  le_min (winW_pos m).le (le_ciInf fun _ => abs_nonneg _)

theorem gap_le_abs (m k : ℕ) (x : EFin G) (h : G) : gap m k x ≤ |x.1 h - winC m k| :=
  (min_le_right _ _).trans (ciInf_le (gap_bdd m k x) h)

theorem gap_smul (m k : ℕ) (g : G) (x : EFin G) : gap m k (g • x) = gap m k x := by
  unfold gap
  congr 1
  simp only [EFin.smul_apply]
  exact Equiv.iInf_comp (g := fun h => |x.1 h - winC m k|) (Equiv.mulLeft g⁻¹)

theorem gap_le_add (m k : ℕ) (x y : EFin G) : gap m k x ≤ gap m k y + dist1 x y := by
  have h1 : (⨅ h : G, |x.1 h - winC m k|) - dist1 x y ≤ ⨅ h : G, |y.1 h - winC m k| := by
    refine le_ciInf fun h => ?_
    have h2 := ciInf_le (gap_bdd m k x) h
    have h3 := abs_sub_le_dist1 x y h
    have h4 : |x.1 h - winC m k| ≤ |x.1 h - y.1 h| + |y.1 h - winC m k| := abs_sub_le _ _ _
    linarith
  unfold gap
  have h5 := dist1_nonneg x y
  rcases le_total (winW m) (⨅ h : G, |y.1 h - winC m k|) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith)

theorem abs_gap_sub_le (m k : ℕ) (x y : EFin G) : |gap m k x - gap m k y| ≤ dist1 x y := by
  rw [abs_le]
  have h1 := gap_le_add m k x y
  have h2 := gap_le_add m k y x
  rw [dist1_comm y x] at h2
  constructor <;> linarith

theorem continuous_of_dist1_le {Z : Type*} [TopologicalSpace Z] {f : Z → EFin G} (hf : Continuous f)
    (φ : EFin G → ℝ) (C : ℝ) (hφ : ∀ x y, |φ x - φ y| ≤ C * dist1 x y) :
    Continuous fun z => φ (f z) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  have h1 : Filter.Tendsto (fun z => C * dist1 (f z) (f z₀)) (𝓝 z₀) (𝓝 (C * 0)) :=
    (tendsto_dist1 (F := 𝓝 z₀) (f := f) (x := f z₀)
      fun g => (EFin.continuous_apply' hf g).continuousAt).const_mul C
  rw [mul_zero] at h1
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun z => hφ _ _) h1)

theorem continuous_gap {Z : Type*} [TopologicalSpace Z] {f : Z → EFin G} (hf : Continuous f)
    (m k : ℕ) : Continuous fun z => gap m k (f z) :=
  continuous_of_dist1_le hf _ 1 fun x y => by rw [one_mul]; exact abs_gap_sub_le m k x y

/-- Some window contains no coordinate of `x`. -/
theorem exists_gap_eq (m : ℕ) (x : EFin G) (hx : x.1.support.ncard ≤ m) :
    ∃ k ≤ m, gap m k x = winW m := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ∀ k : Fin (m + 1), ∃ h : G, |x.1 h - winC m k| < winW m := by
    intro k
    have h2 := lt_of_le_of_ne (gap_le m k x) (hcon k (Nat.lt_succ_iff.1 k.2))
    unfold gap at h2
    rw [min_lt_iff] at h2
    exact exists_lt_of_ciInf_lt (h2.resolve_left (lt_irrefl _))
  choose f hf using h1
  have hmem : ∀ k, f k ∈ x.finite_supp.toFinset := by
    intro k
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    have h2 := hf k
    rw [h0, zero_sub, abs_neg] at h2
    exact absurd ((winW_le_winC m k).trans (le_abs_self _)) (not_le.2 h2)
  have hinj : Function.Injective f := by
    intro k l hkl
    by_contra hne
    have hk := hf k
    have hl := hf l
    rw [← hkl] at hl
    have h3 : |winC m k - winC m l| < 2 * winW m := by
      have := abs_sub_le (winC m k) (x.1 (f k)) (winC m l)
      rw [abs_sub_comm (winC m k) (x.1 (f k))] at this
      linarith
    have h4 : winC m k - winC m l = 2 * winW m * ((k : ℤ) - (l : ℤ) : ℤ) := by
      unfold winC; push_cast; ring
    rw [h4, abs_mul, abs_of_pos (by linarith [winW_pos m])] at h3
    have h5 : |(((k : ℤ) - (l : ℤ) : ℤ) : ℝ)| < 1 := by
      by_contra h6
      push Not at h6
      nlinarith [winW_pos m]
    have h6 : |(k : ℤ) - (l : ℤ)| < 1 := by exact_mod_cast h5
    have h7 := Int.abs_lt_one_iff.1 h6
    exact hne (Fin.ext (by omega))
  have hcard := Finset.card_le_card_of_injective (s := (Finset.univ : Finset (Fin (m + 1))))
    (t := x.finite_supp.toFinset) (f := fun k => ⟨f k.1, hmem _⟩)
    (fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab)))
  rw [Finset.card_univ, Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ x.finite_supp] at hcard
  omega

/-! ### The label map -/

/-- The smoothed indicator function of `{h | x h > c_k}`. -/
def bump (m k : ℕ) (x : EFin G) (h : G) : ℝ := ramp ((x.1 h - winC m k) * (2 / winW m))

theorem ramp_lip (a b : ℝ) : |ramp a - ramp b| ≤ |a - b| := by
  unfold ramp
  rw [max_comm 0, max_comm 0, min_comm 1, min_comm 1]
  refine (abs_max_sub_max_le_abs (min (1 / 2 + a) 1) (min (1 / 2 + b) 1) 0).trans ?_
  have h := abs_min_sub_min_le_max (1 / 2 + a) 1 (1 / 2 + b) 1
  simpa using h

theorem bump_nonneg (m k : ℕ) (x : EFin G) (h : G) : 0 ≤ bump m k x h := ramp_nonneg _

theorem bump_eq_zero {m k : ℕ} {x : EFin G} {h : G} (hh : x.1 h - winC m k ≤ -(winW m / 4)) :
    bump m k x h = 0 := by
  refine ramp_of_le ?_
  have := winW_pos m
  rw [mul_div_assoc', div_le_iff₀ this]
  linarith

theorem bump_eq_one {m k : ℕ} {x : EFin G} {h : G} (hh : winW m / 4 ≤ x.1 h - winC m k) :
    bump m k x h = 1 := by
  refine ramp_of_ge ?_
  have := winW_pos m
  rw [mul_div_assoc', le_div_iff₀ this]
  linarith

theorem support_bump (m k : ℕ) (x : EFin G) : (bump m k x).support ⊆ x.1.support := by
  intro h hh h0
  refine hh (bump_eq_zero ?_)
  rw [h0]
  linarith [winW_le_winC m k, winW_pos m]

theorem finite_support_bump (m k : ℕ) (x : EFin G) : (bump m k x).support.Finite :=
  x.finite_supp.subset (support_bump m k x)

/-- The total mass of `bump`. -/
def bumpSum (m k : ℕ) (x : EFin G) : ℝ := ∑ᶠ h, bump m k x h

theorem one_le_bumpSum {m k : ℕ} (hk : k ≤ m) {x : EFin G} (hx : x.1.support.ncard ≤ m) :
    1 ≤ bumpSum m k x := by
  classical
  have h1 : ∃ h, 1 / ((m : ℝ) + 1) ≤ x.1 h := by
    by_contra hcon
    push Not at hcon
    have h2 := x.sum_eq_finset x.finite_supp.toFinset (by simp)
    have h3 : ∑ h ∈ x.finite_supp.toFinset, x.1 h ≤
        ∑ h ∈ x.finite_supp.toFinset, 1 / ((m : ℝ) + 1) :=
      Finset.sum_le_sum fun h _ => (hcon h).le
    rw [h2, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ x.finite_supp] at h3
    have h4 : (x.1.support.ncard : ℝ) ≤ m := by exact_mod_cast hx
    have h5 : (0 : ℝ) < m + 1 := by positivity
    rw [mul_one_div, le_div_iff₀ h5] at h3
    linarith
  obtain ⟨h, hh⟩ := h1
  have h2 : bump m k x h = 1 := bump_eq_one (by linarith [winC_add_lt m k hk, winW_pos m])
  rw [← h2]
  exact single_le_finsum h (finite_support_bump m k x) (bump_nonneg m k x)

theorem bumpSum_lip (m k : ℕ) (x y : EFin G) :
    |bumpSum m k x - bumpSum m k y| ≤ 2 / winW m * dist1 x y := by
  classical
  set s := x.finite_supp.toFinset ∪ y.finite_supp.toFinset
  have hx : x.1.support ⊆ s := fun g hg => by simp [s, hg]
  have hy : y.1.support ⊆ s := fun g hg => by simp [s, hg]
  rw [bumpSum, bumpSum, finsum_eq_sum_of_support_subset _ ((support_bump m k x).trans hx),
    finsum_eq_sum_of_support_subset _ ((support_bump m k y).trans hy), ← Finset.sum_sub_distrib,
    dist1_eq_sum x y s hx hy, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  refine (ramp_lip _ _).trans (le_of_eq ?_)
  have := winW_pos m
  rw [← sub_mul, abs_mul, sub_sub_sub_cancel_right, abs_of_pos (by positivity : 0 < 2 / winW m),
    mul_comm]

theorem bump_smul (m k : ℕ) (g : G) (x : EFin G) (h : G) :
    bump m k (g • x) h = bump m k x (g⁻¹ * h) := rfl

/-- The weight of the `k`-th window at the parameter `t`. -/
def winR (m : ℕ) (L t : ℝ) : ℝ := max 0 (t / L - winW m / 2)

/-- The weight of the original label. -/
def winK (m : ℕ) (L : ℝ) (t : ℕ → ℝ) : ℝ :=
  max 0 (winW m / 4 - ∑ k ∈ Finset.range (m + 1), winR m L (t k))

theorem winR_nonneg (m : ℕ) (L t : ℝ) : 0 ≤ winR m L t := le_max_left _ _
theorem winK_nonneg (m : ℕ) (L : ℝ) (t : ℕ → ℝ) : 0 ≤ winK m L t := le_max_left _ _

/-- The unnormalised label. -/
def preLab (m : ℕ) (L : ℝ) (t : ℕ → ℝ) (x : EFin G) (h : G) : ℝ :=
  winK m L t * x.1 h + ∑ k ∈ Finset.range (m + 1), winR m L (t k) * bump m k x h

/-- The new label. -/
def newLab (m : ℕ) (L : ℝ) (t : ℕ → ℝ) (x : EFin G) : EFin G := EFin.ofFun (preLab m L t x) x

theorem preLab_nonneg (m : ℕ) (L : ℝ) (t : ℕ → ℝ) (x : EFin G) (h : G) : 0 ≤ preLab m L t x h :=
  add_nonneg (mul_nonneg (winK_nonneg _ _ _) (x.nonneg h))
    (Finset.sum_nonneg fun k _ => mul_nonneg (winR_nonneg _ _ _) (bump_nonneg _ _ _ _))

theorem support_preLab (m : ℕ) (L : ℝ) (t : ℕ → ℝ) (x : EFin G) :
    (preLab m L t x).support ⊆ x.1.support := by
  intro h hh h0
  refine hh ?_
  have : ∀ k, bump m k x h = 0 := fun k => by
    by_contra h1; exact support_bump m k x h1 h0
  simp [preLab, h0, this]

theorem finite_support_preLab (m : ℕ) (L : ℝ) (t : ℕ → ℝ) (x : EFin G) :
    (preLab m L t x).support.Finite := x.finite_supp.subset (support_preLab m L t x)

theorem sum_preLab (m : ℕ) (L : ℝ) (t : ℕ → ℝ) (x : EFin G) :
    ∑ᶠ h, preLab m L t x h =
      winK m L t + ∑ k ∈ Finset.range (m + 1), winR m L (t k) * bumpSum m k x := by
  classical
  have hx : x.1.support ⊆ x.finite_supp.toFinset := by simp
  rw [finsum_eq_sum_of_support_subset _ ((support_preLab m L t x).trans hx)]
  simp only [preLab]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, x.sum_eq_finset _ hx, mul_one, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, bumpSum, finsum_eq_sum_of_support_subset _ ((support_bump m k x).trans hx)]

theorem sum_preLab_pos (m : ℕ) (L : ℝ) (t : ℕ → ℝ) (x : EFin G) (hx : x.1.support.ncard ≤ m) :
    0 < ∑ᶠ h, preLab m L t x h := by
  rw [sum_preLab]
  have h1 : ∑ k ∈ Finset.range (m + 1), winR m L (t k) ≤
      ∑ k ∈ Finset.range (m + 1), winR m L (t k) * bumpSum m k x :=
    Finset.sum_le_sum fun k hk => le_mul_of_one_le_right (winR_nonneg _ _ _)
      (one_le_bumpSum (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hx)
  have h2 : winW m / 4 - ∑ k ∈ Finset.range (m + 1), winR m L (t k) ≤ winK m L t := le_max_right _ _
  linarith [winW_pos m]

theorem newLab_apply (m : ℕ) (L : ℝ) (t : ℕ → ℝ) (x : EFin G) (hx : x.1.support.ncard ≤ m) (h : G) :
    (newLab m L t x).1 h = preLab m L t x h / ∑ᶠ h, preLab m L t x h :=
  EFin.ofFun_apply (preLab_nonneg m L t x) (finite_support_preLab m L t x)
    (sum_preLab_pos m L t x hx) x h

theorem smul_newLab (m : ℕ) (L : ℝ) (t : ℕ → ℝ) (g : G) (x : EFin G) :
    g • newLab m L t x = newLab m L t (g • x) := EFin.smul_ofFun g _ x

theorem continuous_newLab {Z : Type*} [TopologicalSpace Z] (m : ℕ) (L : ℝ) {t : Z → ℕ → ℝ}
    {f : Z → EFin G} (ht : ∀ k, Continuous fun z => t z k) (hf : Continuous f)
    (hm : ∀ z, (f z).1.support.ncard ≤ m) : Continuous fun z => newLab m L (t z) (f z) := by
  have hR : ∀ k, Continuous fun z => winR m L (t z k) := fun k =>
    continuous_const.max (((ht k).div_const L).sub continuous_const)
  have hK : Continuous fun z => winK m L (t z) :=
    continuous_const.max (continuous_const.sub (continuous_finsetSum _ fun k _ => hR k))
  refine EFin.continuous_mk' fun h => ?_
  simp only [newLab_apply m L _ _ (hm _)]
  refine Continuous.div ?_ ?_ fun z => (sum_preLab_pos m L _ _ (hm z)).ne'
  · refine (hK.mul (EFin.continuous_apply' hf h)).add (continuous_finsetSum _ fun k _ =>
      (hR k).mul ?_)
    exact continuous_ramp.comp (((EFin.continuous_apply' hf h).sub continuous_const).mul
      continuous_const)
  · simp only [sum_preLab]
    exact hK.add (continuous_finsetSum _ fun k _ =>
      (hR k).mul (continuous_of_dist1_le hf _ _ (bumpSum_lip m k)))

/-- Local constancy of the new label in the active region. -/
theorem newLab_congr {m : ℕ} {L : ℝ} (hL : 32 / winW m ≤ L) {t : ℕ → ℝ} {x y : EFin G}
    (hx : x.1.support.ncard ≤ m) (hxy : dist1 x y ≤ winW m / 8)
    (hact : ∀ k ≤ m, |L * gap m k x - t k| ≤ 2) : newLab m L t x = newLab m L t y := by
  have hw := winW_pos m
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hL1 : 2 / L ≤ winW m / 16 := by
    rw [div_le_iff₀ hw] at hL
    rw [div_le_iff₀ hL0]
    linarith
  have h1 : ∀ k ≤ m, |gap m k x - t k / L| ≤ winW m / 16 := by
    intro k hk
    have h2 : gap m k x - t k / L = (L * gap m k x - t k) / L := by field_simp
    rw [h2, abs_div, abs_of_pos hL0]
    exact (div_le_div_of_nonneg_right (hact k hk) hL0.le).trans hL1
  have hK : winK m L t = 0 := by
    obtain ⟨k, hk, hgk⟩ := exists_gap_eq m x hx
    refine max_eq_left ?_
    have h2 : winR m L (t k) ≤ ∑ k ∈ Finset.range (m + 1), winR m L (t k) :=
      Finset.single_le_sum (f := fun k => winR m L (t k)) (fun _ _ => winR_nonneg _ _ _)
        (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))
    have h3 : t k / L - winW m / 2 ≤ winR m L (t k) := le_max_right _ _
    have h4 := abs_le.1 (h1 k hk)
    rw [hgk] at h4
    linarith [h4.2]
  have hB : ∀ k ≤ m, winR m L (t k) ≠ 0 → ∀ h, bump m k x h = bump m k y h := by
    intro k hk hR h
    have h2 : winW m / 2 < t k / L := by
      by_contra h3
      exact hR (max_eq_left (by linarith))
    have h3 := (abs_le.1 (h1 k hk)).1
    have h4 := gap_le_abs m k x h
    have h5 := abs_sub_le_dist1 x y h
    have h6 := abs_le.1 (h5.trans hxy)
    have h7 : 7 * winW m / 16 ≤ |x.1 h - winC m k| := by linarith
    rcases le_abs.1 h7 with h8 | h8
    · rw [bump_eq_one (by linarith), bump_eq_one (by linarith [h6.2])]
    · rw [bump_eq_zero (by linarith), bump_eq_zero (by linarith [h6.1])]
  have hP : preLab m L t x = preLab m L t y := by
    funext h
    simp only [preLab, hK, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases hR : winR m L (t k) = 0
    · rw [hR, zero_mul, zero_mul]
    · rw [hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hR h]
  have hc : (∀ g, 0 ≤ preLab m L t x g) ∧ (preLab m L t x).support.Finite ∧
      0 < ∑ᶠ g, preLab m L t x g :=
    ⟨preLab_nonneg _ _ _ _, finite_support_preLab _ _ _ _, sum_preLab_pos m L t x hx⟩
  ext g
  rw [newLab, newLab, EFin.ofFun_apply hc.1 hc.2.1 hc.2.2, ← hP,
    EFin.ofFun_apply hc.1 hc.2.1 hc.2.2]

end Bost
