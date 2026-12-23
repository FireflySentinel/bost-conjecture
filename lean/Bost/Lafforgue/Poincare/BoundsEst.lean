module

public import Bost.Lafforgue.Poincare.BoundsAE

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)
theorem sch_eLpNorm_le_of_lintegral {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure α} {g : α → E} {h : α → F} (hg : AEStronglyMeasurable g μ)
    (hh : AEStronglyMeasurable h μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) {A : ℝ≥0∞}
    (H : ∫⁻ y, ‖g y‖ₑ ^ p.toReal ∂μ ≤ A ^ p.toReal * ∫⁻ z, ‖h z‖ₑ ^ p.toReal ∂μ) :
    eLpNorm g p μ ≤ A * eLpNorm h p μ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hg,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hh]
  calc (∫⁻ y, ‖g y‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) ≤
        (A ^ p.toReal * ∫⁻ z, ‖h z‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow H (by positivity)
    _ = A * (∫⁻ z, ‖h z‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq.ne', ENNReal.rpow_one]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem sch_continuous_wt (s : ℝ) : Continuous fun z : V => wt s z := by
  unfold wt
  fun_prop

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_enorm_wt_smul (s : ℝ) (z : V) (v : Lam V) :
    ‖wt s z • v‖ₑ = ENNReal.ofReal (wt s z) * ‖v‖ₑ := by
  rw [enorm_smul, Real.enorm_of_nonneg (show 0 ≤ wt s z from (Real.exp_pos _).le)]

theorem sch_lintegral_raw_le {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O)
    {Φ : (V → Lam V) → V → Lam V} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hΦ : ∀ (f : V → Lam V) (y : V), ‖Φ f y‖ₑ ≤
      K * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), C.schT O j (fun z => ‖f z‖ₑ) y) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ (s q : ℝ), 1 ≤ q → ∀ f : V → Lam V, Measurable (fun z => ‖f z‖ₑ) →
      ∫⁻ y, ‖wt s y • Φ f y‖ₑ ^ q ∂C.vol ≤
        (A * ENNReal.ofReal (Real.exp (|s| * 3))) ^ q * ∫⁻ z, ‖wt s z • f z‖ₑ ^ q ∂C.vol := by
  choose E hE hEb using fun j => C.sch_T_bound hO j
  set N : ℕ := Module.finrank ℝ V + 1 with hNdef
  obtain ⟨Ef, hEfdef⟩ : ∃ Ef : ℝ≥0∞, Ef = ∑ j ∈ Finset.range N, E j := ⟨_, rfl⟩
  have hEf : Ef ≠ ∞ := hEfdef ▸ ENNReal.sum_ne_top.2 fun j _ => hE j
  have hEj : ∀ j ∈ Finset.range N, E j ≤ Ef := fun j hj =>
    hEfdef ▸ Finset.single_le_sum (fun i _ => zero_le) hj
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by simp [hNdef]
  have hNt : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
  refine ⟨K * (N * Ef), ENNReal.mul_ne_top hK (ENNReal.mul_ne_top hNt hEf), ?_⟩
  intro s q hq f hf
  have hq0 : 0 ≤ q := by linarith
  set e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (|s| * 3)) with hedef
  have he : e ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨W, hWdef⟩ : ∃ W : V → ℝ≥0∞, W = fun z => ENNReal.ofReal (wt s z) * ‖f z‖ₑ := ⟨_, rfl⟩
  have hW : Measurable W := by
    rw [hWdef]
    exact (ENNReal.measurable_ofReal.comp (sch_continuous_wt s).measurable).mul hf
  have hWz : ∀ z, ‖wt s z • f z‖ₑ = W z := fun z => by rw [hWdef, sch_enorm_wt_smul]
  have hTm : ∀ j, Measurable (C.schT O j W) := fun j => C.sch_measurable_T hO j hW
  have hpt : ∀ y, ‖wt s y • Φ f y‖ₑ ≤
      K * e * ∑ j ∈ Finset.range N, C.schT O j W y := by
    intro y
    rw [sch_enorm_wt_smul]
    calc ENNReal.ofReal (wt s y) * ‖Φ f y‖ₑ ≤ ENNReal.ofReal (wt s y) *
          (K * ∑ j ∈ Finset.range N, C.schT O j (fun z => ‖f z‖ₑ) y) :=
          mul_le_mul_right (hΦ f y) _
      _ = K * ∑ j ∈ Finset.range N,
          ENNReal.ofReal (wt s y) * C.schT O j (fun z => ‖f z‖ₑ) y := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ K * ∑ j ∈ Finset.range N, e * C.schT O j W y := by
          refine mul_le_mul_right (Finset.sum_le_sum fun j _ => ?_) _
          rw [hWdef]
          exact C.sch_T_weight hO j s _ y
      _ = K * e * ∑ j ∈ Finset.range N, C.schT O j W y := by
          rw [← Finset.mul_sum, mul_assoc]
  calc ∫⁻ y, ‖wt s y • Φ f y‖ₑ ^ q ∂C.vol
      ≤ ∫⁻ y, (K * e) ^ q * (∑ j ∈ Finset.range N, C.schT O j W y) ^ q ∂C.vol := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0]
        exact ENNReal.rpow_le_rpow (hpt y) hq0
    _ ≤ ∫⁻ y, (K * e) ^ q * ((N : ℝ≥0∞) ^ (q - 1) *
          ∑ j ∈ Finset.range N, C.schT O j W y ^ q) ∂C.vol := by
        refine lintegral_mono fun y => mul_le_mul_right ?_ _
        have := sch_rpow_sum_le (Finset.range N) (fun j => C.schT O j W y) hq
        simpa using this
    _ = (K * e) ^ q * ((N : ℝ≥0∞) ^ (q - 1) *
          ∑ j ∈ Finset.range N, ∫⁻ y, C.schT O j W y ^ q ∂C.vol) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0
            (ENNReal.mul_ne_top hK he)),
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hNt),
          lintegral_finsetSum _ fun j _ => (hTm j).pow_const q]
    _ ≤ (K * e) ^ q * ((N : ℝ≥0∞) ^ (q - 1) *
          ∑ j ∈ Finset.range N, Ef ^ q * ∫⁻ z, W z ^ q ∂C.vol) := by
        refine mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun j hj => ?_) _) _
        exact (hEb j q hq W hW).trans
          (mul_le_mul_left (ENNReal.rpow_le_rpow (hEj j hj) hq0) _)
    _ = (K * (N * Ef) * e) ^ q * ∫⁻ z, ‖wt s z • f z‖ₑ ^ q ∂C.vol := by
        simp only [hWz]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hNq : (N : ℝ≥0∞) ^ (q - 1) * N = (N : ℝ≥0∞) ^ q := by
          conv_rhs => rw [show q = (q - 1) + 1 by ring]
          rw [ENNReal.rpow_add _ _ hN0 hNt, ENNReal.rpow_one]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, ENNReal.mul_rpow_of_nonneg _ _ hq0,
          ENNReal.mul_rpow_of_nonneg _ _ hq0, ENNReal.mul_rpow_of_nonneg _ _ hq0, ← hNq]
        ring

theorem sch_raw_bound {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O)
    {Φ : (V → Lam V) → V → Lam V} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hΦ : ∀ (f : V → Lam V) (y : V), ‖Φ f y‖ₑ ≤
      K * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), C.schT O j (fun z => ‖f z‖ₑ) y)
    (hcongr : ∀ f g : V → Lam V, f =ᵐ[C.vol] g → Φ f = Φ g)
    (hsm : ∀ f : V → Lam V, StronglyMeasurable f → StronglyMeasurable (Φ f)) :
    ∃ c r : ℝ, 0 ≤ c ∧ 0 ≤ r ∧ ∀ (s : ℝ) (p : ℝ≥0∞) (f : V → Lam V),
      1 ≤ p → p ≠ ∞ → AEStronglyMeasurable f C.vol →
        AEStronglyMeasurable (Φ f) C.vol ∧
          eLpNorm (fun A => wt s A • Φ f A) p C.vol ≤
            ENNReal.ofReal (c * Real.exp (|s| * r)) * eLpNorm (fun A => wt s A • f A) p C.vol := by
  obtain ⟨A, hA, hAb⟩ := C.sch_lintegral_raw_le hO hK hΦ
  refine ⟨A.toReal, 3, ENNReal.toReal_nonneg, by norm_num, fun s p f hp hpt hf => ?_⟩
  have hg : StronglyMeasurable (hf.mk f) := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[C.vol] hf.mk f := hf.ae_eq_mk
  rw [hcongr f (hf.mk f) hfg]
  refine ⟨(hsm _ hg).aestronglyMeasurable, ?_⟩
  have hw : Continuous fun z : V => wt s z := sch_continuous_wt s
  have hfeq : eLpNorm (fun A => wt s A • f A) p C.vol =
      eLpNorm (fun A => wt s A • hf.mk f A) p C.vol :=
    eLpNorm_congr_ae (hfg.mono fun z hz => by simp only [hz])
  rw [hfeq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA]
  have hp1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp
    simpa using this
  exact sch_eLpNorm_le_of_lintegral
    (hw.aestronglyMeasurable.smul (hsm _ hg).aestronglyMeasurable)
    (hw.aestronglyMeasurable.smul hg.aestronglyMeasurable) hp hpt
    (hAb s p.toReal hp1 _ hg.enorm)

theorem sch_Kraw_bound : ∃ c r : ℝ, 0 ≤ c ∧ 0 ≤ r ∧ ∀ (s : ℝ) (p : ℝ≥0∞) (f : V → Lam V),
    1 ≤ p → p ≠ ∞ → AEStronglyMeasurable f C.vol →
      AEStronglyMeasurable (C.Kraw f) C.vol ∧
        eLpNorm (fun A => wt s A • C.Kraw f A) p C.vol ≤
          ENNReal.ofReal (c * Real.exp (|s| * r)) * eLpNorm (fun A => wt s A • f A) p C.vol := by
  obtain ⟨K, hK, hKb⟩ := C.sch_enorm_Kraw_le
  exact C.sch_raw_bound (Or.inl rfl) hK hKb (fun f g h => C.sch_Kraw_congr_ae h)
    (fun f hf => C.sch_sm_frmT fun k => C.sch_sm_Kloc _ (fun k => C.sch_sm_unfrm hf k) k)

theorem sch_Eraw_bound : ∃ c r : ℝ, 0 ≤ c ∧ 0 ≤ r ∧ ∀ (s : ℝ) (p : ℝ≥0∞) (f : V → Lam V),
    1 ≤ p → p ≠ ∞ → AEStronglyMeasurable f C.vol →
      AEStronglyMeasurable (C.Eraw f) C.vol ∧
        eLpNorm (fun A => wt s A • C.Eraw f A) p C.vol ≤
          ENNReal.ofReal (c * Real.exp (|s| * r)) * eLpNorm (fun A => wt s A • f A) p C.vol := by
  obtain ⟨K, hK, hKb⟩ := C.sch_enorm_Eraw_le
  exact C.sch_raw_bound (Or.inr rfl) hK hKb (fun f g h => C.sch_Eraw_congr_ae h)
    (fun f hf => C.sch_sm_frmT fun k => C.sch_sm_Eloc _ (fun k => C.sch_sm_unfrm hf k) k)

end Chart

end Bost.Lafforgue
