module

public import Bost.Lafforgue.Poincare.EquivariantNearKernel

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def schPSet (T : Set ℝ) (x : V) (F : V → ℝ≥0∞) (y : V) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (C.tauW x u) *
    (∫⁻ t in T, ENNReal.ofReal (C.dist u y) * F (C.geod u t y)) ∂C.vol

theorem schPSet_local {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioc (0:ℝ) 1)
    {x c : V} {ρ R : ℝ} (hx : C.dist x c ≤ ρ) (hR : ρ + Real.sqrt 2 ≤ R)
    {F G : V → ℝ≥0∞} (hFG : ∀ z ∈ C.schBall c R, F z = G z) {y : V}
    (hy : y ∈ C.schBall c R) : C.schPSet T x F y = C.schPSet T x G y := by
  unfold schPSet
  refine lintegral_congr fun u => ?_
  by_cases hτ : C.tauW x u = 0
  · simp [hτ]
  have hu : C.dist u c ≤ R := by
    have h1 := C.sch_dist_le_of_tauW_ne' hτ
    have h2 := C.dist_triangle u x c
    linarith
  have hyc : C.dist y c ≤ R := by
    have : C.dist c y ≤ R := hy
    rwa [C.dist_comm]
  congr 1
  refine setLIntegral_congr_fun hT (fun t ht => ?_)
  rw [hFG]
  show C.dist c (C.geod u t y) ≤ R
  rw [C.dist_comm]
  exact C.sch_dist_geod_le_of_le u y c (Ioc_subset_Icc_self (hTs ht)) hyc hu

theorem schPSet_le_ball {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioc (0:ℝ) 1)
    {Ct : ℝ} (hCt : ∀ x y, C.tauW x y ≤ Ct) {x c : V} {ρ R : ℝ}
    (hx : C.dist x c ≤ ρ) (hR : ρ+Real.sqrt 2 ≤ R) (F : V → ℝ≥0∞) (y : V) (hy : y ∈ C.schBall c R) :
    C.schPSet T x F y ≤ (ENNReal.ofReal Ct * ENNReal.ofReal (2*R)) *
      ∫⁻ u in C.schBall c R, ∫⁻ t in T, (C.schBall c R).indicator F (C.geod u t y) ∂volume ∂C.vol := by
  rw [C.schPSet_local hT hTs hx hR (fun z hz => (indicator_of_mem hz F).symm) hy]
  unfold schPSet
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ← lintegral_indicator (C.sch_measurableSet_ball c R)]
  refine lintegral_mono fun u => ?_
  by_cases hu : u ∈ C.schBall c R
  · rw [indicator_of_mem hu,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hdu : C.dist u y ≤ 2*R := by
      have h1 := C.dist_triangle u c y
      rw [C.dist_comm u c] at h1
      linarith [show C.dist c u ≤ R from hu,show C.dist c y ≤ R from hy]
    rw [← mul_assoc]
    exact mul_le_mul_left (mul_le_mul' (ENNReal.ofReal_le_ofReal (hCt x u)) (ENNReal.ofReal_le_ofReal hdu)) _
  · have hτ : C.tauW x u = 0 := by
      have h := C.sch_tau_le_ind hCt hx hR u
      rw [indicator_of_notMem hu] at h
      exact (ENNReal.ofReal_eq_zero.1 (nonpos_iff_eq_zero.1 h)).antisymm (C.tauW_nonneg _ _)
    simp [hτ]

theorem schPSet_ball_bound {ρ R : ℝ} (hR : ρ + Real.sqrt 2 ≤ R) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ T : Set ℝ, MeasurableSet T → T ⊆ Ioc (0:ℝ) 1 →
      ∀ p : ℝ, 1 ≤ p → ∀ (x c : V), C.dist x c ≤ ρ → ∀ F : V → ℝ≥0∞, Measurable F →
        ∫⁻ y in C.schBall c R, C.schPSet T x F y ^ p ∂C.vol ≤
          (D * volume T) ^ p * ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol := by
  obtain ⟨Ct, -, hCt⟩ := C.sch_tauW_le
  obtain ⟨M, hMt, hMb⟩ := C.sch_lintegral_geod_le (2 * R)
  let vB := C.vol (Metric.closedBall (0 : V) R)
  let κ := ENNReal.ofReal Ct * ENNReal.ofReal (2*R)
  let J : ℝ≥0∞ := M * 2 ^ Module.finrank ℝ V
  have hvB : vB ≠ ∞ := C.sch_vol_closedBall_ne_top R
  have hκ : κ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hJ : J ≠ ∞ := ENNReal.mul_ne_top hMt (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  refine ⟨κ * max vB 1 * max J 1, ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hκ (sch_max_ne_top hvB)) (sch_max_ne_top hJ), ?_⟩
  intro T hT hTs p hp x c hx F hF
  have hp0 : 0 < p := by linarith
  have hBm := C.sch_measurableSet_ball c R
  have hvol : C.vol (C.schBall c R) = vB := C.sch_vol_ball c R
  let G := (C.schBall c R).indicator F
  let H := fun z => G z ^ p
  have hG : Measurable G := hF.indicator hBm
  have hH : Measurable H := hG.pow_const p
  have hTm : volume T ≠ ∞ := ((measure_mono hTs).trans_lt (by rw [Real.volume_Ioc]; simp)).ne
  have hHint : ∫⁻ z, H z ∂C.vol = ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol := by
    rw [← lintegral_indicator hBm]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ C.schBall c R
    · simp [H,G,hz]
    · simp [H,G,hz,ENNReal.zero_rpow_of_pos hp0]
  let A := vB * volume T
  have hA : A ≠ ∞ := ENNReal.mul_ne_top hvB hTm
  have hybound : ∀ y ∈ C.schBall c R, C.schPSet T x F y ^ p ≤
      κ ^ p * A ^ (p-1) * ∫⁻ u in C.schBall c R, ∫⁻ t in T, H (C.geod u t y) ∂volume ∂C.vol := by
    intro y hy
    have hg : Measurable fun q : V × ℝ => G (C.geod q.1 q.2 y) :=
      hG.comp (C.sch_measurable_geod_comp measurable_fst measurable_snd measurable_const)
    have heq : (∫⁻ u in C.schBall c R, ∫⁻ t in T, G (C.geod u t y) ∂volume ∂C.vol) =
      ∫⁻ q : V × ℝ, G (C.geod q.1 q.2 y) ∂((C.vol.restrict (C.schBall c R)).prod (volume.restrict T)) :=
      (lintegral_prod _ hg.aemeasurable).symm
    have heq' : (∫⁻ u in C.schBall c R, ∫⁻ t in T, H (C.geod u t y) ∂volume ∂C.vol) =
      ∫⁻ q : V × ℝ, G (C.geod q.1 q.2 y) ^ p ∂((C.vol.restrict (C.schBall c R)).prod (volume.restrict T)) :=
      (lintegral_prod _ (hg.pow_const p).aemeasurable).symm
    have hb := ENNReal.rpow_le_rpow (C.schPSet_le_ball hT hTs hCt hx hR F y hy) hp0.le
    change _ ≤ (κ * ∫⁻ u in C.schBall c R, ∫⁻ t in T, G (C.geod u t y) ∂volume ∂C.vol) ^ p at hb
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, heq] at hb
    refine hb.trans ?_
    rw [mul_assoc,heq']
    apply mul_le_mul_right
    have h := sch_lintegral_holder ((C.vol.restrict (C.schBall c R)).prod (volume.restrict T))
      (a := fun _ : V × ℝ => 1) (H := fun q => G (C.geod q.1 q.2 y)) aemeasurable_const hg.aemeasurable hp
    have hmass : ((C.vol.restrict (C.schBall c R)).prod (volume.restrict T)) Set.univ = A := by
      rw [← Set.univ_prod_univ, Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ,hvol]
    simpa [hmass] using h
  have hm3 : Measurable fun q : (V × ℝ) × V => H (C.geod q.2 q.1.2 q.1.1) :=
    hH.comp (C.sch_measurable_geod_comp measurable_snd measurable_fst.snd measurable_fst.fst)
  have hm2 : Measurable fun q : V × ℝ => ∫⁻ u in C.schBall c R, H (C.geod u q.2 q.1) ∂C.vol :=
    hm3.lintegral_prod_right'
  have hswap : (∫⁻ y in C.schBall c R, ∫⁻ u in C.schBall c R, ∫⁻ t in T, H (C.geod u t y) ∂volume ∂C.vol ∂C.vol) =
    ∫⁻ t in T, ∫⁻ y in C.schBall c R, ∫⁻ u in C.schBall c R, H (C.geod u t y) ∂C.vol ∂C.vol ∂volume := by
    calc (∫⁻ y in C.schBall c R, ∫⁻ u in C.schBall c R, ∫⁻ t in T, H (C.geod u t y) ∂volume ∂C.vol ∂C.vol) =
        (∫⁻ y in C.schBall c R, ∫⁻ t in T, ∫⁻ u in C.schBall c R, H (C.geod u t y) ∂C.vol ∂volume ∂C.vol) := by
          refine lintegral_congr fun y => ?_
          have hm : Measurable fun q : V × ℝ => H (C.geod q.1 q.2 y) :=
            hH.comp (C.sch_measurable_geod_comp measurable_fst measurable_snd measurable_const)
          exact lintegral_lintegral_swap (f := fun u t => H (C.geod u t y)) hm.aemeasurable
      _ = _ := lintegral_lintegral_swap (f := fun y t => ∫⁻ u in C.schBall c R, H (C.geod u t y) ∂C.vol) hm2.aemeasurable
  calc _ ≤ (∫⁻ y in C.schBall c R, κ ^ p * A ^ (p-1) * ∫⁻ u in C.schBall c R,
      ∫⁻ t in T, H (C.geod u t y) ∂volume ∂C.vol ∂C.vol) := setLIntegral_mono' hBm hybound
    _ = κ ^ p * A ^ (p-1) * ∫⁻ t in T, ∫⁻ y in C.schBall c R,
          ∫⁻ u in C.schBall c R, H (C.geod u t y) ∂C.vol ∂C.vol ∂volume := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le hκ)
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) hA)),hswap]
    _ ≤ κ ^ p * A ^ (p-1) * ∫⁻ _ in T, vB * (J * ∫⁻ z, H z ∂C.vol) ∂volume := by
      apply mul_le_mul_right
      refine setLIntegral_mono' hT fun t ht => ?_
      have h := C.sch_double_geod_le hMb c (hTs ht) hH
      rwa [hvol] at h
    _ = κ ^ p * A ^ p * J * ∫⁻ z, H z ∂C.vol := by
      rw [setLIntegral_const]
      have he : A ^ (p-1) * A = A ^ p := by
        calc A ^ (p-1) * A = A ^ (p-1) * A ^ (1:ℝ) := by rw [ENNReal.rpow_one]
          _ = A ^ (p-1+1) := (ENNReal.rpow_add_of_nonneg (x := A) (p-1) 1 (by linarith) zero_le_one).symm
          _ = A ^ p := by ring_nf
      calc _ = κ ^ p * (A ^ (p-1) * A) * J * ∫⁻ z, H z ∂C.vol := by dsimp [A]; ring
        _ = _ := by rw [he]
    _ ≤ (κ * max vB 1 * max J 1 * volume T) ^ p * ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol := by
      rw [hHint]
      apply mul_le_mul_left
      have hJp : J ≤ (max J 1) ^ p := (le_max_left _ _).trans (ENNReal.le_rpow_self_of_one_le (le_max_right _ _) hp)
      change κ ^ p * (vB * volume T) ^ p * J ≤ (κ * max vB 1 * max J 1 * volume T) ^ p
      rw [ENNReal.mul_rpow_of_nonneg (vB) (volume T) hp0.le, ENNReal.mul_rpow_of_nonneg (κ * max vB 1 * max J 1) (volume T) hp0.le,
        ENNReal.mul_rpow_of_nonneg (κ * max vB 1) (max J 1) hp0.le, ENNReal.mul_rpow_of_nonneg κ (max vB 1) hp0.le]
      calc κ ^ p * (vB ^ p * (volume T)^p) * J ≤ κ ^ p * ((max vB 1) ^ p * (volume T) ^ p) * (max J 1) ^ p := by
            exact mul_le_mul' (mul_le_mul_right (mul_le_mul_left (ENNReal.rpow_le_rpow (le_max_left _ _) hp0.le) _) _) hJp
        _ = _ := by ring

end Chart

end Bost.Lafforgue
