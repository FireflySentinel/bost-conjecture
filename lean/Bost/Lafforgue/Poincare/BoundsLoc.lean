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

theorem sch_chain_eq_zero_of_ball {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ)
    {F : V → ℝ≥0∞} {y : V} (hF : ∀ z ∈ C.schBall y (Real.sqrt 2 + Real.sqrt 2), F z = 0)
    (xs : Fin (j + 1) → V) (hxs : xs ∈ C.schS j y (Real.sqrt 2)) :
    C.schChain O j xs F y = 0 := by
  have hy : y ∈ C.schBall y (Real.sqrt 2 + Real.sqrt 2) := by
    show C.dist y y ≤ _
    rw [C.dist_self]
    positivity
  rw [C.sch_chain_local hO j xs (c := y) (ρ := Real.sqrt 2) (R := Real.sqrt 2 + Real.sqrt 2) hxs
    le_rfl (G := fun z => 0 * F z) (fun z hz => by rw [hF z hz, zero_mul]) hy,
    C.sch_chain_const_mul hO j xs ENNReal.zero_ne_top F y, zero_mul]

theorem sch_T_eq_zero_of_ball {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ)
    {F : V → ℝ≥0∞} {y : V} (hF : ∀ z ∈ C.schBall y (Real.sqrt 2 + Real.sqrt 2), F z = 0) :
    C.schT O j F y = 0 := by
  unfold schT
  have h : (C.schS j y (Real.sqrt 2)).indicator (fun xs => C.schChain O j xs F y) =
      fun _ => 0 := by
    funext xs
    by_cases hxs : xs ∈ C.schS j y (Real.sqrt 2)
    · rw [indicator_of_mem hxs, C.sch_chain_eq_zero_of_ball hO j hF xs hxs]
    · rw [indicator_of_notMem hxs]
  rw [h, lintegral_zero]

theorem sch_Kraw_propagation : ∃ r : ℝ, ∀ (f : V → Lam V) (y : V),
    (∀ z, C.dist y z ≤ r → f z = 0) → C.Kraw f y = 0 := by
  obtain ⟨K, -, hK⟩ := C.sch_enorm_Kraw_le
  refine ⟨Real.sqrt 2 + Real.sqrt 2, fun f y hf => ?_⟩
  have h0 : ∀ z ∈ C.schBall y (Real.sqrt 2 + Real.sqrt 2), ‖f z‖ₑ = 0 := fun z hz => by
    rw [hf z hz]
    exact enorm_zero
  have hs : ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
      C.schT C.schP j (fun z => ‖f z‖ₑ) y = 0 :=
    Finset.sum_eq_zero fun j _ => C.sch_T_eq_zero_of_ball (Or.inl rfl) j h0
  have h := hK f y
  rw [hs, mul_zero, nonpos_iff_eq_zero] at h
  exact enorm_eq_zero.1 h

theorem sch_Eraw_propagation : ∃ r : ℝ, ∀ (f : V → Lam V) (y : V),
    (∀ z, C.dist y z ≤ r → f z = 0) → C.Eraw f y = 0 := by
  obtain ⟨K, -, hK⟩ := C.sch_enorm_Eraw_le
  refine ⟨Real.sqrt 2 + Real.sqrt 2, fun f y hf => ?_⟩
  have h0 : ∀ z ∈ C.schBall y (Real.sqrt 2 + Real.sqrt 2), ‖f z‖ₑ = 0 := fun z hz => by
    rw [hf z hz]
    exact enorm_zero
  have hs : ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
      C.schT C.schQ j (fun z => ‖f z‖ₑ) y = 0 :=
    Finset.sum_eq_zero fun j _ => C.sch_T_eq_zero_of_ball (Or.inr rfl) j h0
  have h := hK f y
  rw [hs, mul_zero, nonpos_iff_eq_zero] at h
  exact enorm_eq_zero.1 h

theorem sch_T_Q_sum_le : ∃ (E : ℝ≥0∞) (R : ℝ), E ≠ ∞ ∧ ∀ F : V → ℝ≥0∞, Measurable F → ∀ y : V,
    ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), C.schT C.schQ j F y ≤
      E * ∫⁻ z in C.schBall y R, F z ∂C.vol := by
  choose E R hE hb using fun j => C.sch_T_Q_le j (Real.sqrt 2)
  refine ⟨∑ j ∈ Finset.range (Module.finrank ℝ V + 1), E j,
    ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), |R j|,
    ENNReal.sum_ne_top.2 fun j _ => hE j, fun F hF y => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => (hb j F hF y).trans (mul_le_mul_right ?_ _)
  refine lintegral_mono_set fun z hz => ?_
  have hz' : C.dist y z ≤ R j := hz
  have h1 : R j ≤ |R j| := le_abs_self _
  have h2 : |R j| ≤ ∑ i ∈ Finset.range (Module.finrank ℝ V + 1), |R i| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (R i)) hj
  show C.dist y z ≤ _
  linarith

theorem sch_loc_bound {E' : Type*} [NormedAddCommGroup E'] {f g : V → Lam V}
    (hf : LocallyIntegrable f C.vol) (hfg : f =ᵐ[C.vol] g) {x : E'} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (c : V) (R : ℝ) (h : ‖x‖ₑ ≤ K * ∫⁻ z in C.schBall c R, ‖g z‖ₑ ∂C.vol) :
    ‖x‖ ≤ K.toReal * ∫ z in C.schBall c R, ‖f z‖ ∂C.vol := by
  have hint : IntegrableOn f (C.schBall c R) C.vol :=
    hf.integrableOn_isCompact (C.sch_isCompact_ball c R)
  have hI : ∫⁻ z in C.schBall c R, ‖g z‖ₑ ∂C.vol =
      ENNReal.ofReal (∫ z in C.schBall c R, ‖f z‖ ∂C.vol) := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hint]
    exact lintegral_congr_ae (ae_restrict_of_ae (hfg.mono fun z hz => congrArg (fun v => ‖v‖ₑ) hz.symm))
  have h0 : 0 ≤ ∫ z in C.schBall c R, ‖f z‖ ∂C.vol := integral_nonneg fun z => norm_nonneg _
  rw [hI, ← ofReal_norm, ← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg h0)] at h
  exact h

theorem sch_Eraw_local : ∃ c r : ℝ, ∀ (f : V → Lam V) (_hf : LocallyIntegrable f C.vol) (y : V),
    ‖C.Eraw f y‖ ≤ c * ∫ z in {z | C.dist y z ≤ r}, ‖f z‖ ∂C.vol := by
  obtain ⟨K, hK, hKb⟩ := C.sch_enorm_Eraw_le
  obtain ⟨E, R, hE, hb⟩ := C.sch_T_Q_sum_le
  refine ⟨(K * E).toReal, R, fun f hf y => ?_⟩
  have hfm := hf.aestronglyMeasurable
  rw [C.sch_Eraw_congr_ae hfm.ae_eq_mk]
  refine C.sch_loc_bound hf hfm.ae_eq_mk (ENNReal.mul_ne_top hK hE) y R ?_
  calc ‖C.Eraw (hfm.mk f) y‖ₑ
      ≤ K * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          C.schT C.schQ j (fun z => ‖hfm.mk f z‖ₑ) y := hKb _ y
    _ ≤ K * (E * ∫⁻ z in C.schBall y R, ‖hfm.mk f z‖ₑ ∂C.vol) :=
        mul_le_mul_right (hb _ hfm.stronglyMeasurable_mk.enorm y) _
    _ = _ := (mul_assoc _ _ _).symm

theorem sch_E0raw_local : ∃ c r : ℝ, ∀ (f : V → Lam V) (_hf : LocallyIntegrable f C.vol),
    ‖C.E0raw f‖ ≤ c * ∫ z in {z | ‖z‖ ≤ r}, ‖f z‖ ∂C.vol := by
  obtain ⟨K, hK, hKb⟩ := C.sch_enorm_E0raw_le
  obtain ⟨E, R, hE, hb⟩ := C.sch_T_Q_sum_le
  refine ⟨(K * E).toReal, R, fun f hf => ?_⟩
  have hfm := hf.aestronglyMeasurable
  have hset : {z : V | ‖z‖ ≤ R} = C.schBall 0 R := by
    ext z
    show ‖z‖ ≤ R ↔ C.dist 0 z ≤ R
    rw [C.dist_zero_left]
  rw [C.sch_E0raw_congr_ae hfm.ae_eq_mk, hset]
  refine C.sch_loc_bound hf hfm.ae_eq_mk (ENNReal.mul_ne_top hK hE) 0 R ?_
  calc ‖C.E0raw (hfm.mk f)‖ₑ
      ≤ K * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          C.schT C.schQ j (fun z => ‖hfm.mk f z‖ₑ) 0 := hKb _
    _ ≤ K * (E * ∫⁻ z in C.schBall 0 R, ‖hfm.mk f z‖ₑ ∂C.vol) :=
        mul_le_mul_right (hb _ hfm.stronglyMeasurable_mk.enorm 0) _
    _ = _ := (mul_assoc _ _ _).symm

end Chart

end Bost.Lafforgue
