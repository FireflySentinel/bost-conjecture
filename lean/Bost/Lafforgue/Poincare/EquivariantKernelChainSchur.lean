module

public import Bost.Lafforgue.Poincare.EquivariantKernelTail

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def schChainSet (T : Set ℝ) : (j : ℕ) → (Fin (j + 1) → V) → (V → ℝ≥0∞) → V → ℝ≥0∞
  | 0, xs, F => C.schPSet T (xs 0) F
  | j + 1, xs, F => C.schP (xs (Fin.last (j+1))) (schChainSet T j (Fin.init xs) F)

noncomputable def schTSet (T : Set ℝ) (j : ℕ) (F : V → ℝ≥0∞) (y : V) : ℝ≥0∞ :=
  ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator (fun xs => C.schChainSet T j xs F y) xs
    ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)

theorem schChainSet_measurable (T : Set ℝ) (j : ℕ)
    {F : V → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : (Fin (j + 1) → V) × V => C.schChainSet T j p.1 F p.2 := by
  induction j with
  | zero =>
    have h := C.schPSet_measurable_param T (α := Fin (0 + 1) → V) (H := fun p => F p.2)
      (hF.comp measurable_snd)
    have hm : Measurable fun q : (Fin (0+1) → V) × V => (q.1, q.1 0, q.2) :=
      measurable_fst.prodMk (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)
    simpa only [Function.comp_def,schChainSet] using h.comp hm
  | succ j ih =>
    have hi : Measurable fun p : (Fin (j + 1 + 1) → V) × V => (Fin.init p.1, p.2) :=
      ((measurable_pi_iff.2 fun _ => measurable_pi_apply _).comp measurable_fst).prodMk
        measurable_snd
    have hH : Measurable fun p : (Fin (j + 1 + 1) → V) × V =>
        C.schChainSet T j (Fin.init p.1) F p.2 :=
      ih.comp hi
    have h := C.sch_measurable_schP_param hH
    have hm : Measurable fun q : (Fin (j+1+1) → V) × V => (q.1,q.1 (Fin.last (j+1)),q.2) :=
      measurable_fst.prodMk (((measurable_pi_apply (Fin.last (j+1))).comp measurable_fst).prodMk measurable_snd)
    simpa only [Function.comp_def,schChainSet] using h.comp hm

theorem schChainSet_measurable_y (T : Set ℝ) (j : ℕ) (xs : Fin (j+1) → V) {F : V → ℝ≥0∞} (hF : Measurable F) :
    Measurable (C.schChainSet T j xs F) :=
  (C.schChainSet_measurable T j hF).comp (measurable_const.prodMk measurable_id)

theorem schTSet_measurable (T : Set ℝ) (j : ℕ) {F : V → ℝ≥0∞} (hF : Measurable F) :
    Measurable (C.schTSet T j F) := by
  unfold schTSet
  exact ((C.sch_measurable_indicator_S j (Real.sqrt 2) (C.schChainSet_measurable T j hF)).comp measurable_swap).lintegral_prod_right'

theorem schChainSet_bound (j : ℕ) {ρ R : ℝ} (hR : ρ + Real.sqrt 2 ≤ R) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ T : Set ℝ, MeasurableSet T → T ⊆ Ioc (0:ℝ) 1 →
      ∀ p : ℝ, 1 ≤ p → ∀ (c : V) (xs : Fin (j + 1) → V), (∀ i, C.dist (xs i) c ≤ ρ) →
      ∀ F : V → ℝ≥0∞, Measurable F →
        ∫⁻ y in C.schBall c R, C.schChainSet T j xs F y ^ p ∂C.vol ≤
          (D * volume T)^p * ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol := by
  induction j with
  | zero =>
    obtain ⟨D,hD,hb⟩ := C.schPSet_ball_bound hR
    exact ⟨D,hD,fun T hT hTs p hp c xs hxs F hF => hb T hT hTs p hp (xs 0) c (hxs 0) F hF⟩
  | succ j ih =>
    obtain ⟨D₁,hD₁,hb₁⟩ := C.sch_schP_ball_bound hR
    obtain ⟨D₂,hD₂,hb₂⟩ := ih
    refine ⟨D₁*D₂,ENNReal.mul_ne_top hD₁ hD₂,fun T hT hTs p hp c xs hxs F hF => ?_⟩
    have hm := C.schChainSet_measurable_y T j (Fin.init xs) hF
    change (∫⁻ y in C.schBall c R, C.schP (xs (Fin.last (j+1))) (C.schChainSet T j (Fin.init xs) F) y ^ p ∂C.vol) ≤ _
    calc _ ≤ D₁ ^ p * ∫⁻ z in C.schBall c R, C.schChainSet T j (Fin.init xs) F z ^ p ∂C.vol :=
          hb₁ p hp _ c (hxs _) _ hm
      _ ≤ D₁ ^ p * ((D₂ * volume T)^p * ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol) :=
          mul_le_mul_right (hb₂ T hT hTs p hp c (Fin.init xs) (fun i => hxs _) F hF) _
      _ = _ := by simp only [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ p)]; ring

theorem schTSet_bound (j : ℕ) :
    ∃ E : ℝ≥0∞, E ≠ ∞ ∧ ∀ T : Set ℝ, MeasurableSet T → T ⊆ Ioc (0:ℝ) 1 → ∀ p : ℝ, 1 ≤ p → ∀ F : V → ℝ≥0∞, Measurable F →
      ∫⁻ y, C.schTSet T j F y ^ p ∂C.vol ≤ (E * volume T) ^ p * ∫⁻ z, F z ^ p ∂C.vol := by
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  obtain ⟨D, hD, hb⟩ := C.schChainSet_bound j (ρ := 2 * Real.sqrt 2) (R := 3 * Real.sqrt 2)
    (by linarith)
  obtain ⟨a, hadef⟩ : ∃ a : ℝ≥0∞, a = C.vol (Metric.closedBall (0 : V) (Real.sqrt 2)) ^ (j + 1) :=
    ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ≥0∞,
      b = C.vol (Metric.closedBall (0 : V) (5 * Real.sqrt 2)) ^ (j + 1) := ⟨_, rfl⟩
  have ha : a ≠ ∞ := hadef ▸ ENNReal.pow_ne_top (C.sch_vol_closedBall_ne_top _)
  have hb' : b ≠ ∞ := hbdef ▸ ENNReal.pow_ne_top (C.sch_vol_closedBall_ne_top _)
  refine ⟨max a 1 * max b 1 * D,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (sch_max_ne_top ha) (sch_max_ne_top hb')) hD, ?_⟩
  intro T hT hTs p hp F hF
  have hp0 : 0 ≤ p := by linarith
  have hTm : volume T ≠ ∞ := ((measure_mono hTs).trans_lt (by rw [Real.volume_Ioc]; simp)).ne
  have hmc := C.schChainSet_measurable T j hF
  have hpt : ∀ y, C.schTSet T j F y ^ p ≤ a ^ (p - 1) *
      ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator (fun xs => C.schChainSet T j xs F y ^ p) xs
        ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
    intro y
    have hS := C.sch_measurableSet_S j y (Real.sqrt 2)
    have hmy : Measurable fun xs => C.schChainSet T j xs F y := by
      have h1 : Measurable fun xs : Fin (j + 1) → V => (xs, y) :=
        measurable_id.prodMk measurable_const
      simpa only [Function.comp_def] using hmc.comp h1
    have e1 : C.schTSet T j F y = ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator 1 xs *
        C.schChainSet T j xs F y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
      unfold schTSet
      refine lintegral_congr fun xs => ?_
      by_cases h : xs ∈ C.schS j y (Real.sqrt 2)
      · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    have e2 : ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator
          (fun xs => C.schChainSet T j xs F y ^ p) xs ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) =
        ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator 1 xs * C.schChainSet T j xs F y ^ p
          ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
      refine lintegral_congr fun xs => ?_
      by_cases h : xs ∈ C.schS j y (Real.sqrt 2)
      · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    have e3 : ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator 1 xs
        ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) = a := by
      rw [lintegral_indicator_one hS, C.sch_pi_S, hadef]
    rw [e1, e2, ← e3]
    exact sch_lintegral_holder _ ((measurable_one.indicator hS).aemeasurable) hmy.aemeasurable hp
  have hxs : ∀ xs : Fin (j + 1) → V,
      ∫⁻ y, (C.schS j y (Real.sqrt 2)).indicator (fun xs => C.schChainSet T j xs F y ^ p) xs
          ∂C.vol ≤
        (D * volume T) ^ p * ∫⁻ z, (C.schS j z (5 * Real.sqrt 2)).indicator 1 xs * F z ^ p ∂C.vol := by
    intro xs
    by_cases hne : ∃ y0, xs ∈ C.schS j y0 (Real.sqrt 2)
    · obtain ⟨y0, hy0⟩ := hne
      have hy0' : ∀ i, C.dist (xs i) y0 ≤ Real.sqrt 2 := hy0
      have hcl : ∀ i, C.dist (xs i) (xs 0) ≤ 2 * Real.sqrt 2 := by
        intro i
        have h1 := hy0' i
        have h2 := hy0' 0
        have h3 := C.dist_triangle (xs i) y0 (xs 0)
        rw [C.dist_comm y0 (xs 0)] at h3
        linarith
      have hmy := C.schChainSet_measurable_y T j xs hF
      calc ∫⁻ y, (C.schS j y (Real.sqrt 2)).indicator (fun xs => C.schChainSet T j xs F y ^ p) xs
            ∂C.vol
          ≤ ∫⁻ y, (C.schBall (xs 0) (3 * Real.sqrt 2)).indicator
              (fun y => C.schChainSet T j xs F y ^ p) y ∂C.vol := by
            refine lintegral_mono fun y => ?_
            by_cases hy : xs ∈ C.schS j y (Real.sqrt 2)
            · have h0 : C.dist (xs 0) y ≤ Real.sqrt 2 :=
                (show ∀ i, C.dist (xs i) y ≤ Real.sqrt 2 from hy) 0
              have hyB : y ∈ C.schBall (xs 0) (3 * Real.sqrt 2) := by
                show C.dist (xs 0) y ≤ 3 * Real.sqrt 2
                linarith
              rw [indicator_of_mem hy, indicator_of_mem hyB]
            · rw [indicator_of_notMem hy]
              exact zero_le
        _ = ∫⁻ y in C.schBall (xs 0) (3 * Real.sqrt 2), C.schChainSet T j xs F y ^ p ∂C.vol :=
            lintegral_indicator (C.sch_measurableSet_ball _ _) _
        _ ≤ (D * volume T) ^ p * ∫⁻ z in C.schBall (xs 0) (3 * Real.sqrt 2), F z ^ p ∂C.vol :=
            hb T hT hTs p hp (xs 0) xs hcl F hF
        _ ≤ (D * volume T) ^ p * ∫⁻ z, (C.schS j z (5 * Real.sqrt 2)).indicator 1 xs * F z ^ p ∂C.vol := by
            refine mul_le_mul_right ?_ _
            rw [← lintegral_indicator (C.sch_measurableSet_ball _ _)]
            refine lintegral_mono fun z => ?_
            by_cases hz : z ∈ C.schBall (xs 0) (3 * Real.sqrt 2)
            · have hzS : xs ∈ C.schS j z (5 * Real.sqrt 2) := by
                show ∀ i, C.dist (xs i) z ≤ 5 * Real.sqrt 2
                intro i
                have h1 := hcl i
                have h2 : C.dist (xs 0) z ≤ 3 * Real.sqrt 2 := hz
                have h3 := C.dist_triangle (xs i) (xs 0) z
                linarith
              rw [indicator_of_mem hz, indicator_of_mem hzS, Pi.one_apply, one_mul]
            · rw [indicator_of_notMem hz]
              exact zero_le
    · push Not at hne
      have h0 : ∀ y, (C.schS j y (Real.sqrt 2)).indicator
          (fun xs => C.schChainSet T j xs F y ^ p) xs = 0 :=
        fun y => indicator_of_notMem (hne y) _
      simp only [h0, lintegral_zero]
      exact zero_le
  have hjoint : Measurable fun q : V × (Fin (j + 1) → V) =>
      (C.schS j q.1 (Real.sqrt 2)).indicator (fun xs => C.schChainSet T j xs F q.1 ^ p) q.2 :=
    (C.sch_measurable_indicator_S j (Real.sqrt 2)
      (f := fun q => C.schChainSet T j q.1 F q.2 ^ p) (hmc.pow_const p)).comp measurable_swap
  have hK : Measurable fun q : (Fin (j + 1) → V) × V =>
      (C.schS j q.2 (5 * Real.sqrt 2)).indicator 1 q.1 * F q.2 ^ p :=
    (C.sch_measurable_indicator_S j (5 * Real.sqrt 2) (f := fun _ => (1 : ℝ≥0∞))
      measurable_const).mul ((hF.comp measurable_snd).pow_const p)
  have hbz : ∀ z, ∫⁻ xs, (C.schS j z (5 * Real.sqrt 2)).indicator 1 xs
      ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) = b := by
    intro z
    rw [lintegral_indicator_one (C.sch_measurableSet_S j z _), C.sch_pi_S, hbdef]
  calc ∫⁻ y, C.schTSet T j F y ^ p ∂C.vol
      ≤ ∫⁻ y, a ^ (p - 1) * ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator
          (fun xs => C.schChainSet T j xs F y ^ p) xs
          ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) ∂C.vol := lintegral_mono hpt
    _ = a ^ (p - 1) * ∫⁻ xs, ∫⁻ y, (C.schS j y (Real.sqrt 2)).indicator
          (fun xs => C.schChainSet T j xs F y ^ p) xs ∂C.vol
          ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ha)]
        congr 1
        exact lintegral_lintegral_swap (f := fun y xs => (C.schS j y (Real.sqrt 2)).indicator
          (fun xs => C.schChainSet T j xs F y ^ p) xs) hjoint.aemeasurable
    _ ≤ a ^ (p - 1) * ∫⁻ xs, (D * volume T) ^ p * ∫⁻ z, (C.schS j z (5 * Real.sqrt 2)).indicator 1 xs *
          F z ^ p ∂C.vol ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) :=
        mul_le_mul_right (lintegral_mono hxs) _
    _ = a ^ (p - 1) * ((D * volume T) ^ p * ∫⁻ z, (∫⁻ xs, (C.schS j z (5 * Real.sqrt 2)).indicator 1 xs
          ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) * F z ^ p ∂C.vol) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 (ENNReal.mul_ne_top hD hTm))]
        congr 2
        rw [lintegral_lintegral_swap (f := fun xs z =>
          (C.schS j z (5 * Real.sqrt 2)).indicator 1 xs * F z ^ p) hK.aemeasurable]
        refine lintegral_congr fun z => ?_
        exact lintegral_mul_const _ (measurable_one.indicator (C.sch_measurableSet_S j z _))
    _ = a ^ (p - 1) * b * (D * volume T) ^ p * ∫⁻ z, F z ^ p ∂C.vol := by
        simp only [hbz]
        rw [lintegral_const_mul' _ _ hb']
        ring
    _ ≤ (max a 1 * max b 1 * D * volume T) ^ p * ∫⁻ z, F z ^ p ∂C.vol := by
        refine mul_le_mul_left ?_ _
        rw [mul_assoc (max a 1 * max b 1) D (volume T), ENNReal.mul_rpow_of_nonneg (max a 1 * max b 1) (D * volume T) hp0]
        exact mul_le_mul_left (sch_const_rpow_le hp) _


end Chart

end Bost.Lafforgue
