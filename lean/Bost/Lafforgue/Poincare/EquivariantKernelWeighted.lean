module

public import Bost.Lafforgue.Poincare.EquivariantKernelKloc

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem schPSet_mono (T : Set ℝ) (x : V) {F G : V → ℝ≥0∞} (h : F ≤ G) (y : V) :
    C.schPSet T x F y ≤ C.schPSet T x G y := by
  unfold schPSet
  exact lintegral_mono fun _ => mul_le_mul_right (lintegral_mono fun _ => mul_le_mul_right (h _) _) _

theorem schChainSet_mono (T : Set ℝ) (j : ℕ) (xs : Fin (j+1) → V) {F G : V → ℝ≥0∞} (h : F ≤ G) (y : V) :
    C.schChainSet T j xs F y ≤ C.schChainSet T j xs G y := by
  induction j generalizing y with
  | zero => exact C.schPSet_mono T _ h y
  | succ j ih => exact C.sch_schP_mono _ (fun z => ih (Fin.init xs) z) y

theorem schPSet_const_mul (T : Set ℝ) (x : V) {c : ℝ≥0∞} (hc : c ≠ ∞) (F : V → ℝ≥0∞) (y : V) :
    C.schPSet T x (fun z => c * F z) y = c * C.schPSet T x F y := by
  unfold schPSet
  have hin : ∀ u, ∫⁻ t in T, ENNReal.ofReal (C.dist u y) * (c * F (C.geod u t y)) =
      c * ∫⁻ t in T, ENNReal.ofReal (C.dist u y) * F (C.geod u t y) := by
    intro u
    rw [← lintegral_const_mul' c _ hc]
    congr 1
    funext t
    ring
  simp only [hin]
  rw [← lintegral_const_mul' c _ hc]
  congr 1
  funext u
  ring

theorem schChainSet_const_mul (T : Set ℝ) (j : ℕ) (xs : Fin (j+1) → V) {c : ℝ≥0∞} (hc : c ≠ ∞) (F : V → ℝ≥0∞) (y : V) :
    C.schChainSet T j xs (fun z => c * F z) y = c * C.schChainSet T j xs F y := by
  induction j generalizing y with
  | zero => exact C.schPSet_const_mul T _ hc F y
  | succ j ih =>
    have he : C.schChainSet T j (Fin.init xs) (fun z => c * F z) = fun z => c * C.schChainSet T j (Fin.init xs) F z :=
      funext fun z => ih (Fin.init xs) z
    rw [schChainSet,schChainSet,he,C.sch_schP_const_mul _ hc]

theorem schChainSet_local {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioc (0:ℝ) 1) (j : ℕ)
    (xs : Fin (j+1) → V) {c : V} {ρ R : ℝ} (hxs : ∀ i, C.dist (xs i) c ≤ ρ) (hR : ρ + Real.sqrt 2 ≤ R)
    {F G : V → ℝ≥0∞} (hFG : ∀ z ∈ C.schBall c R, F z = G z) {y : V} (hy : y ∈ C.schBall c R) :
    C.schChainSet T j xs F y = C.schChainSet T j xs G y := by
  induction j generalizing y with
  | zero => exact C.schPSet_local hT hTs (hxs 0) hR hFG hy
  | succ j ih => exact C.sch_schP_local (hxs _) hR (fun z hz => ih (Fin.init xs) (fun i => hxs _) hz) hy

theorem schTSet_weight {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioc (0:ℝ) 1) (j : ℕ) (s : ℝ)
    (F : V → ℝ≥0∞) (y : V) :
    ENNReal.ofReal (wt s y) * C.schTSet T j F y ≤
      ENNReal.ofReal (Real.exp (|s| * 3)) *
        C.schTSet T j (fun z => ENNReal.ofReal (wt s z) * F z) y := by
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hR : Real.sqrt 2 + Real.sqrt 2 ≤ 3 := by linarith
  have hyy : y ∈ C.schBall y 3 := by
    show C.dist y y ≤ 3
    rw [C.dist_self]
    norm_num
  have hG : (C.schBall y 3).indicator (fun z => ENNReal.ofReal (wt s y) * F z) ≤
      fun z => ENNReal.ofReal (Real.exp (|s| * 3)) * (ENNReal.ofReal (wt s z) * F z) := by
    intro z
    by_cases hz : z ∈ C.schBall y 3
    · rw [indicator_of_mem hz]
      show ENNReal.ofReal (wt s y) * F z ≤
        ENNReal.ofReal (Real.exp (|s| * 3)) * (ENNReal.ofReal (wt s z) * F z)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (C.sch_wt_le s hz)) _
    · rw [indicator_of_notMem hz]
      exact zero_le
  unfold schTSet
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun xs => ?_
  by_cases hxs : xs ∈ C.schS j y (Real.sqrt 2)
  · rw [indicator_of_mem hxs, indicator_of_mem hxs]
    have hxs' : ∀ i, C.dist (xs i) y ≤ Real.sqrt 2 := hxs
    calc ENNReal.ofReal (wt s y) * C.schChainSet T j xs F y
        = C.schChainSet T j xs (fun z => ENNReal.ofReal (wt s y) * F z) y :=
          (C.schChainSet_const_mul T j xs ENNReal.ofReal_ne_top F y).symm
      _ = C.schChainSet T j xs
            ((C.schBall y 3).indicator (fun z => ENNReal.ofReal (wt s y) * F z)) y :=
          C.schChainSet_local hT hTs j xs hxs' hR
            (fun z hz => (indicator_of_mem hz (fun z => ENNReal.ofReal (wt s y) * F z)).symm) hyy
      _ ≤ C.schChainSet T j xs
            (fun z => ENNReal.ofReal (Real.exp (|s| * 3)) * (ENNReal.ofReal (wt s z) * F z)) y :=
          C.schChainSet_mono T j xs hG y
      _ = ENNReal.ofReal (Real.exp (|s| * 3)) *
            C.schChainSet T j xs (fun z => ENNReal.ofReal (wt s z) * F z) y :=
          C.schChainSet_const_mul T j xs ENNReal.ofReal_ne_top _ y
  · rw [indicator_of_notMem hxs, indicator_of_notMem hxs, mul_zero, mul_zero]

theorem schTSet_norm_bound (j : ℕ) :
    ∃ E : ℝ≥0∞, E ≠ ∞ ∧ ∀ T : Set ℝ, MeasurableSet T → T ⊆ Ioc (0:ℝ) 1 → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ F : V → ℝ≥0∞, Measurable F →
      eLpNorm (C.schTSet T j F) p C.vol ≤ E * volume T * eLpNorm F p C.vol := by
  obtain ⟨E,hE,hb⟩ := C.schTSet_bound j
  refine ⟨E,hE,fun T hT hTs p hp hpt F hF => ?_⟩
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (C.schTSet_measurable T j hF).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hF.aestronglyMeasurable]
  simp only [enorm_eq_self]
  refine (ENNReal.rpow_le_rpow (hb T hT hTs p.toReal hq1 F hF) (by positivity : 0 ≤ 1/p.toReal)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/p.toReal), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

theorem schTSet_sum_weighted_bound (S : ℝ) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ T : Set ℝ, MeasurableSet T → T ⊆ Ioc (0:ℝ) 1 → ∀ (s : ℝ) (p : ℝ≥0∞), |s| ≤ S → 1 ≤ p → p ≠ ∞ →
      ∀ f : V → Lam V, Measurable f → eLpNorm (fun y => ENNReal.ofReal (wt s y) *
        ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schTSet T j (fun z => ‖f z‖ₑ) y) p C.vol ≤
        M * volume T * eLpNorm (fun z => wt s z • f z) p C.vol := by
  choose E hE hb using fun j => C.schTSet_norm_bound j
  let e := ENNReal.ofReal (Real.exp (S*3))
  let M₀ := ∑ j ∈ Finset.range (Module.finrank ℝ V+1), E j
  refine ⟨e*M₀, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun j _ => hE j),
    fun T hT hTs s p hs hp hpt f hf => ?_⟩
  let F := fun z => ‖f z‖ₑ
  let W := fun z => ENNReal.ofReal (wt s z) * F z
  have hF : Measurable F := hf.enorm
  have hW : Measurable W := (ENNReal.measurable_ofReal.comp (sch_continuous_wt s).measurable).mul hF
  let Y := fun y => ENNReal.ofReal (wt s y) * ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schTSet T j F y
  let Z : V → ℝ≥0∞ := ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schTSet T j W
  have hY : Measurable Y := (ENNReal.measurable_ofReal.comp (sch_continuous_wt s).measurable).mul
    (Finset.measurable_sum _ fun j _ => C.schTSet_measurable T j hF)
  have he : ENNReal.ofReal (Real.exp (|s| * 3)) ≤ e :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  have hyz (y : V) : Y y ≤ e * Z y := by
    simp only [Y,Z,Finset.sum_apply,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (C.schTSet_weight hT hTs j s F y).trans (mul_le_mul_left he _)
  have hnormW : eLpNorm W p C.vol = eLpNorm (fun z => wt s z • f z) p C.vol := by
    have hc : AEStronglyMeasurable (fun z => wt s z • f z) C.vol := (sch_continuous_wt s).aestronglyMeasurable.smul hf.aestronglyMeasurable
    rw [← eLpNorm_enorm _ hc]
    congr 1
    funext z
    exact (sch_enorm_wt_smul s z (f z)).symm
  change eLpNorm Y p C.vol ≤ e*M₀*volume T*eLpNorm (fun z => wt s z • f z) p C.vol
  rw [← hnormW]
  calc eLpNorm Y p C.vol ≤ eLpNorm (fun z => e * Z z) p C.vol :=
      eLpNorm_mono_enorm hY.aestronglyMeasurable fun y => by simpa only [enorm_eq_self] using hyz y
    _ = e * eLpNorm Z p C.vol := eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hp)
    _ ≤ e * (∑ j ∈ Finset.range (Module.finrank ℝ V+1), eLpNorm (C.schTSet T j W) p C.vol) := by
      gcongr
      simpa only [Z] using (eLpNorm_sum_le (μ := C.vol) (f := fun j => C.schTSet T j W) (s := Finset.range (Module.finrank ℝ V+1)) hp)
    _ ≤ e * ∑ j ∈ Finset.range (Module.finrank ℝ V+1), E j * volume T * eLpNorm W p C.vol := by
      gcongr with j hj
      exact hb j T hT hTs p hp hpt W hW
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring


theorem schTSet_const_mul (T : Set ℝ) (j : ℕ) {c : ℝ≥0∞} (hc : c ≠ ∞) (F : V → ℝ≥0∞) (y : V) :
    C.schTSet T j (fun z => c * F z) y = c * C.schTSet T j F y := by
  unfold schTSet
  simp_rw [C.schChainSet_const_mul T j _ hc]
  rw [sch_lintegral_indicator_mul _ _ hc]

theorem schTSet_mono (T : Set ℝ) (j : ℕ) {F G : V → ℝ≥0∞} (h : F ≤ G) (y : V) :
    C.schTSet T j F y ≤ C.schTSet T j G y :=
  lintegral_mono fun xs => Set.indicator_mono (fun xs => C.schChainSet_mono T j xs h y) xs

noncomputable def KrawSet (T : Set ℝ) (f : V → Lam V) : V → Lam V :=
  C.frmT (C.KlocFrom (fun x => C.avgHomSet T x (C.unfrm f)))

theorem KrawSet_weighted_bound (S : ℝ) : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ T : Set ℝ, MeasurableSet T → T ⊆ Ioc (0:ℝ) 1 →
    ∀ (s : ℝ) (p : ℝ≥0∞), |s| ≤ S → 1 ≤ p → p ≠ ∞ → ∀ f : V → Lam V, StronglyMeasurable f →
      eLpNorm (fun y => wt s y • C.KrawSet T f y) p C.vol ≤ M * volume T * eLpNorm (fun z => wt s z • f z) p C.vol := by
  obtain ⟨A,hA,hAb⟩ := C.sch_enorm_frmT
  obtain ⟨B,hB,hBb⟩ := C.schNrm_KlocFromSet
  obtain ⟨D,hD,hDb⟩ := C.sch_nrm_unfrm
  obtain ⟨M,hM,hMb⟩ := C.schTSet_sum_weighted_bound S
  refine ⟨A*B*D*M,ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA hB) hD) hM,fun T hT hTs s p hs hp hpt f hf => ?_⟩
  let F := fun z => ‖f z‖ₑ
  have hu : ∀ k, StronglyMeasurable (C.unfrm f k) := C.sch_sm_unfrm hf
  have hm := C.sch_sm_frmT (C.KlocFrom_measurable (fun x => C.avgHomSet T x (C.unfrm f)) (C.avgHomSet_measurable T (C.unfrm f) hu))
  have hptw (y : V) : ‖C.KrawSet T f y‖ₑ ≤ A*B*D*∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schTSet T j F y := by
    calc _ ≤ A * C.schNrm (C.KlocFrom (fun x=> C.avgHomSet T x (C.unfrm f))) y := hAb _ _
      _ ≤ A*(B*∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schTSet T j (C.schNrm (C.unfrm f)) y) :=
        mul_le_mul_right (hBb T hT hTs _ hu _) _
      _ ≤ A*(B*∑ j ∈ Finset.range (Module.finrank ℝ V+1), D*C.schTSet T j F y) := by
        gcongr with j hj
        rw [← C.schTSet_const_mul T j hD F y]
        exact C.schTSet_mono T j (hDb f) y
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hY : AEStronglyMeasurable (fun y => wt s y • C.KrawSet T f y) C.vol :=
    (sch_continuous_wt s).aestronglyMeasurable.smul hm.aestronglyMeasurable
  calc _ ≤ eLpNorm (fun y => (A*B*D)*(ENNReal.ofReal (wt s y) * ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schTSet T j F y)) p C.vol :=
      eLpNorm_mono_enorm hY fun y => by
        rw [sch_enorm_wt_smul,enorm_eq_self]
        exact (mul_le_mul_right (hptw y) _).trans_eq (by ring)
    _ = (A*B*D) * eLpNorm (fun y => ENNReal.ofReal (wt s y) * ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schTSet T j F y) p C.vol :=
      eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hp)
    _ ≤ (A*B*D) * (M * volume T * eLpNorm (fun z => wt s z • f z) p C.vol) :=
      mul_le_mul_right (hMb T hT hTs s p hs hp hpt f hf.measurable) _
    _ = _ := by ring

end Chart

end Bost.Lafforgue
