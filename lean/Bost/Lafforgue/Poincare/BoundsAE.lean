module

public import Bost.Lafforgue.Poincare.BoundsFrame
public import Bost.Lafforgue.Poincare.BoundsMeas

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem sch_T_mono {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ)
    {F G : V → ℝ≥0∞} (h : F ≤ G) (y : V) : C.schT O j F y ≤ C.schT O j G y := by
  unfold schT
  exact lintegral_mono fun xs => indicator_le_indicator (C.sch_chain_mono hO j xs h y)

theorem sch_T_const_mul {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (F : V → ℝ≥0∞) (y : V) :
    C.schT O j (fun z => c * F z) y = c * C.schT O j F y := by
  unfold schT
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun xs => ?_
  by_cases hx : xs ∈ C.schS j y (Real.sqrt 2)
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    exact C.sch_chain_const_mul hO j xs hc F y
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

theorem sch_sum_T_le {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) {Ku : ℝ≥0∞}
    (hKu : Ku ≠ ∞) {F G : V → ℝ≥0∞} (h : ∀ z, F z ≤ Ku * G z) (y : V) :
    ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), C.schT O j F y ≤
      Ku * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), C.schT O j G y := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← C.sch_T_const_mul hO j hKu]
  exact C.sch_T_mono hO j h y

theorem sch_enorm_Kraw_le : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (f : V → Lam V) (y : V),
    ‖C.Kraw f y‖ₑ ≤
      K * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), C.schT C.schP j (fun z => ‖f z‖ₑ) y := by
  obtain ⟨Kt, hKt, hft⟩ := C.sch_enorm_frmT
  obtain ⟨KK, hKK, hfK⟩ := C.sch_nrm_Kloc
  obtain ⟨Ku, hKu, hfu⟩ := C.sch_nrm_unfrm
  refine ⟨Kt * (KK * Ku), ENNReal.mul_ne_top hKt (ENNReal.mul_ne_top hKK hKu), fun f y => ?_⟩
  calc ‖C.Kraw f y‖ₑ ≤ Kt * C.schNrm (C.Kloc (C.unfrm f)) y := hft (C.Kloc (C.unfrm f)) y
    _ ≤ Kt * (KK * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          C.schT C.schP j (C.schNrm (C.unfrm f)) y) := mul_le_mul_right (hfK _ y) _
    _ ≤ Kt * (KK * (Ku * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          C.schT C.schP j (fun z => ‖f z‖ₑ) y)) :=
        mul_le_mul_right (mul_le_mul_right (C.sch_sum_T_le (Or.inl rfl) hKu (hfu f) y) _) _
    _ = _ := by ring

theorem sch_enorm_Eraw_le : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (f : V → Lam V) (y : V),
    ‖C.Eraw f y‖ₑ ≤
      K * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), C.schT C.schQ j (fun z => ‖f z‖ₑ) y := by
  obtain ⟨Kt, hKt, hft⟩ := C.sch_enorm_frmT
  obtain ⟨KE, hKE, hfE⟩ := C.sch_nrm_Eloc
  obtain ⟨Ku, hKu, hfu⟩ := C.sch_nrm_unfrm
  refine ⟨Kt * (KE * Ku), ENNReal.mul_ne_top hKt (ENNReal.mul_ne_top hKE hKu), fun f y => ?_⟩
  calc ‖C.Eraw f y‖ₑ ≤ Kt * C.schNrm (C.Eloc (C.unfrm f)) y := hft (C.Eloc (C.unfrm f)) y
    _ ≤ Kt * (KE * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          C.schT C.schQ j (C.schNrm (C.unfrm f)) y) := mul_le_mul_right (hfE _ y) _
    _ ≤ Kt * (KE * (Ku * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          C.schT C.schQ j (fun z => ‖f z‖ₑ) y)) :=
        mul_le_mul_right (mul_le_mul_right (C.sch_sum_T_le (Or.inr rfl) hKu (hfu f) y) _) _
    _ = _ := by ring

theorem sch_enorm_E0raw_le : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ f : V → Lam V,
    ‖C.E0raw f‖ₑ ≤
      K * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), C.schT C.schQ j (fun z => ‖f z‖ₑ) 0 := by
  obtain ⟨KE, hKE, hfE⟩ := C.sch_nrm_Eloc
  obtain ⟨Ku, hKu, hfu⟩ := C.sch_nrm_unfrm
  refine ⟨KE * Ku, ENNReal.mul_ne_top hKE hKu, fun f => ?_⟩
  calc ‖C.E0raw f‖ₑ ≤ C.schNrm (C.Eloc (C.unfrm f)) 0 := C.sch_enorm_evalZero _
    _ ≤ KE * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          C.schT C.schQ j (C.schNrm (C.unfrm f)) 0 := hfE _ 0
    _ ≤ KE * (Ku * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          C.schT C.schQ j (fun z => ‖f z‖ₑ) 0) :=
        mul_le_mul_right (C.sch_sum_T_le (Or.inr rfl) hKu (hfu f) 0) _
    _ = _ := by ring

theorem sch_unfrm_congr {f g : V → Lam V} (h : f =ᵐ[C.vol] g) :
    ∀ᵐ z ∂C.vol, ∀ k, C.unfrm f k z = C.unfrm g k z := by
  filter_upwards [h] with z hz k
  unfold unfrm
  rw [hz]

theorem sch_radialAt_ae_congr {ω ω' : TForm V} (h : ∀ᵐ z ∂C.vol, ∀ k, ω k z = ω' k z)
    (k : ℕ) (y : V) : ∀ᵐ u ∂C.vol, C.radialAt u ω k y = C.radialAt u ω' k y := by
  set N := toMeasurable C.vol {z | ¬ ∀ k, ω k z = ω' k z} with hNdef
  have hN0 : C.vol N = 0 := by
    rw [hNdef, measure_toMeasurable]
    exact ae_iff.1 h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hsub : ∀ z, z ∉ N → ∀ k, ω k z = ω' k z := by
    intro z hz
    by_contra hc
    exact hz (subset_toMeasurable _ _ hc)
  have hg : Measurable fun q : V × ℝ => C.geod q.1 q.2 y :=
    C.sch_measurable_geod_comp measurable_fst measurable_snd measurable_const
  have hmeas : MeasurableSet {q : V × ℝ | C.geod q.1 q.2 y ∉ N} := hg hNm.compl
  have h1 : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), ∀ᵐ u ∂C.vol, C.geod u t y ∉ N := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by
      rw [ae_iff]
      simp
    have ht1 : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hne] with t ht ht'
      exact ⟨ht'.1, lt_of_le_of_ne ht'.2 ht⟩
    filter_upwards [ht1] with t ht
    have hnull := C.sch_vol_geod_preimage_null y (s := 1 - t) (by linarith [ht.2])
      (by linarith [ht.1]) hN0
    rw [ae_iff]
    have hset : {u | ¬ C.geod u t y ∉ N} = {u | C.geod y (1 - t) u ∈ N} := by
      congr 1
      funext u
      rw [C.geod_symm u t y, not_not]
    rw [hset]
    exact hnull
  have h2 : ∀ᵐ u ∂C.vol, ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), C.geod u t y ∉ N :=
    (Measure.ae_ae_comm hmeas).2 h1
  filter_upwards [h2] with u hu
  rw [C.sch_radialAt_eq, C.sch_radialAt_eq]
  refine integral_congr_ae ?_
  filter_upwards [hu] with t ht
  unfold schG
  rw [hsub _ ht (k + 1)]

theorem sch_avgHom_congr {ω ω' : TForm V} (h : ∀ᵐ z ∂C.vol, ∀ k, ω k z = ω' k z) (x : V) :
    C.avgHom x ω = C.avgHom x ω' := by
  funext k y
  unfold avgHom
  refine integral_congr_ae ?_
  filter_upwards [C.sch_radialAt_ae_congr h k y] with u hu
  rw [hu]

theorem sch_epsAt_congr {ω ω' : TForm V} (h : ∀ᵐ z ∂C.vol, ∀ k, ω k z = ω' k z) (x : V) :
    C.epsAt x ω = C.epsAt x ω' := by
  unfold epsAt
  refine integral_congr_ae ?_
  filter_upwards [h] with u hu
  rw [hu 0]

theorem sch_chain_congr {ω ω' : TForm V} (h : ∀ᵐ z ∂C.vol, ∀ k, ω k z = ω' k z) (j : ℕ)
    (xs : Fin (j + 1) → V) : C.chain j xs ω = C.chain j xs ω' := by
  induction j with
  | zero => exact C.sch_avgHom_congr h (xs 0)
  | succ j ih =>
    show C.avgHom (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) ω) =
      C.avgHom (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) ω')
    rw [ih]

theorem sch_Kloc_congr {ω ω' : TForm V} (h : ∀ᵐ z ∂C.vol, ∀ k, ω k z = ω' k z) :
    C.Kloc ω = C.Kloc ω' := by
  unfold Kloc termK
  simp only [C.sch_chain_congr h]

theorem sch_termE_congr {ω ω' : TForm V} (h : ∀ᵐ z ∂C.vol, ∀ k, ω k z = ω' k z) (j : ℕ)
    (xs : Fin (j + 1) → V) : C.termE j xs ω = C.termE j xs ω' := by
  cases j with
  | zero =>
    show TForm.smulFun (C.tauW (xs 0)) (constForm (C.epsAt (xs 0) ω)) =
      TForm.smulFun (C.tauW (xs 0)) (constForm (C.epsAt (xs 0) ω'))
    rw [C.sch_epsAt_congr h]
  | succ j =>
    show TForm.smulFun (C.tauW (xs 0)) (C.wedges (j + 1) xs
        (constForm (C.epsAt (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) ω)))) =
      TForm.smulFun (C.tauW (xs 0)) (C.wedges (j + 1) xs
        (constForm (C.epsAt (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) ω'))))
    rw [C.sch_chain_congr h]

theorem sch_Eloc_congr {ω ω' : TForm V} (h : ∀ᵐ z ∂C.vol, ∀ k, ω k z = ω' k z) :
    C.Eloc ω = C.Eloc ω' := by
  unfold Eloc
  simp only [C.sch_termE_congr h]

theorem sch_Kraw_congr_ae {f g : V → Lam V} (h : f =ᵐ[C.vol] g) : C.Kraw f = C.Kraw g := by
  unfold Kraw
  rw [C.sch_Kloc_congr (C.sch_unfrm_congr h)]

theorem sch_Eraw_congr_ae {f g : V → Lam V} (h : f =ᵐ[C.vol] g) : C.Eraw f = C.Eraw g := by
  unfold Eraw
  rw [C.sch_Eloc_congr (C.sch_unfrm_congr h)]

theorem sch_E0raw_congr_ae {f g : V → Lam V} (h : f =ᵐ[C.vol] g) : C.E0raw f = C.E0raw g := by
  unfold E0raw
  rw [C.sch_Eloc_congr (C.sch_unfrm_congr h)]

end Chart

end Bost.Lafforgue
