module

public import Bost.Lafforgue.Poincare.BoundsAE
public import Bost.Lafforgue.Poincare.ActionBase
public import Bost.Lafforgue.Poincare.BoundsEst
public import Bost.Lafforgue.Poincare.WeilAlgCore
public import Bost.Lafforgue.Poincare.BoundsLip

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_G_smul (a : ℂ) (ω : TForm V) (k : ℕ) (u : V) (t : ℝ) (y : V) :
    C.schG (a • ω) k u t y = a • C.schG ω k u t y := by
  ext v
  simp [schG]

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_radialAt_smul (a : ℂ) (ω : TForm V) (u : V) :
    C.radialAt u (a • ω) = a • C.radialAt u ω := by
  funext k y
  rw [C.sch_radialAt_eq, Pi.smul_apply, Pi.smul_apply, C.sch_radialAt_eq, ← integral_smul]
  simp only [C.sch_G_smul]

theorem sch_avgHom_smul (a : ℂ) (ω : TForm V) (x : V) :
    C.avgHom x (a • ω) = a • C.avgHom x ω := by
  funext k y
  simp only [avgHom, Pi.smul_apply, C.sch_radialAt_smul, ← integral_smul]
  congr 1
  funext u
  exact smul_comm _ _ _

theorem sch_chain_smul (a : ℂ) (ω : TForm V) (j : ℕ) (xs : Fin (j + 1) → V) :
    C.chain j xs (a • ω) = a • C.chain j xs ω := by
  induction j with
  | zero => exact C.sch_avgHom_smul a ω _
  | succ j ih =>
    simp only [chain, Function.comp_apply, ih, C.sch_avgHom_smul]

theorem sch_epsAt_smul (a : ℂ) (ω : TForm V) (x : V) :
    C.epsAt x (a • ω) = a * C.epsAt x ω := by
  unfold epsAt
  rw [← smul_eq_mul, ← integral_smul]
  congr 1
  funext u
  change C.tauW x u • (a * evalZero (ω 0 u)) = a • (C.tauW x u • evalZero (ω 0 u))
  exact smul_comm (C.tauW x u) a (evalZero (ω 0 u))

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_constForm_smul (a b : ℂ) : constForm (V := V) (a * b) = a • constForm b := by
  funext k y
  cases k with
  | zero => ext v; simp [constForm]
  | succ k => exact (smul_zero (A := Alt V (k + 1)) a).symm

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_wedge_smul (a : ℂ) (ω : TForm V) (α : V → V →L[ℝ] ℝ) :
    TForm.wedge α (a • ω) = a • TForm.wedge α ω := by
  funext k y
  cases k with
  | zero => exact (smul_zero (A := Alt V 0) a).symm
  | succ k =>
    ext v
    simp only [TForm.wedge, Pi.smul_apply, wedge1, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
      Finset.mul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Algebra.smul_def]
    ring

theorem sch_wedges_smul (a : ℂ) (ω : TForm V) (j : ℕ) (xs : Fin (j + 1) → V) :
    C.wedges j xs (a • ω) = a • C.wedges j xs ω := by
  induction j generalizing ω with
  | zero => rfl
  | succ j ih => simp only [wedges, Function.comp_apply, sch_wedge_smul, ih]

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_smulFun_smul (a : ℂ) (ω : TForm V) (f : V → ℝ) :
    TForm.smulFun f (a • ω) = a • TForm.smulFun f ω := by
  funext k y
  exact smul_comm (f y) a (ω k y)

theorem sch_termK_smul (a : ℂ) (ω : TForm V) (j : ℕ) (xs : Fin (j + 1) → V) :
    C.termK j xs (a • ω) = a • C.termK j xs ω := by
  simp only [termK, C.sch_chain_smul, C.sch_wedges_smul, sch_smulFun_smul]

theorem sch_termE_smul (a : ℂ) (ω : TForm V) (j : ℕ) (xs : Fin (j + 1) → V) :
    C.termE j xs (a • ω) = a • C.termE j xs ω := by
  cases j with
  | zero => simp only [termE, C.sch_epsAt_smul, sch_constForm_smul, sch_smulFun_smul]
  | succ j => simp only [termE, C.sch_chain_smul, C.sch_epsAt_smul, sch_constForm_smul,
      C.sch_wedges_smul, sch_smulFun_smul]

theorem sch_Kloc_smul (a : ℂ) (ω : TForm V) : C.Kloc (a • ω) = a • C.Kloc ω := by
  funext k y
  simp only [Kloc, Pi.smul_apply, C.sch_termK_smul, integral_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem sch_Eloc_smul (a : ℂ) (ω : TForm V) : C.Eloc (a • ω) = a • C.Eloc ω := by
  funext k y
  simp only [Eloc, Pi.smul_apply, C.sch_termE_smul, integral_smul, Finset.smul_sum]

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_G_add (ω η : TForm V) (k : ℕ) (u : V) (t : ℝ) (y : V) :
    C.schG (ω + η) k u t y = C.schG ω k u t y + C.schG η k u t y := by
  ext v
  simp [schG]

theorem sch_sm_avgHom_prod {ω : TForm V} (hω : ∀ k, StronglyMeasurable (ω k))
    (x y : V) (k : ℕ) : StronglyMeasurable
      (fun ut : V × ℝ => C.tauW x ut.1 • C.schG ω k ut.1 ut.2 y) := by
  have ht : StronglyMeasurable fun ut : V × ℝ => C.tauW x ut.1 :=
    (C.sch_continuous_tauW.comp (continuous_const.prodMk continuous_fst)).stronglyMeasurable
  have hmy : Measurable (fun ut : V × ℝ => (ut.1, ut.2, y)) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have hA : StronglyMeasurable fun ut : V × ℝ => ω (k + 1) (C.geod ut.1 ut.2 y) :=
    (hω (k + 1)).comp_measurable (C.sch_continuous_geod.measurable.comp hmy)
  have hv : StronglyMeasurable fun ut : V × ℝ => fderiv ℝ (fun s => C.geod ut.1 s y) ut.2 1 :=
    (C.sch_continuous_fderiv_geod_t.clm_apply continuous_const).stronglyMeasurable.comp_measurable hmy
  have hL : StronglyMeasurable fun ut : V × ℝ => fderiv ℝ (fun z => C.geod ut.1 ut.2 z) y :=
    C.sch_continuous_fderiv_geod_x.stronglyMeasurable.comp_measurable hmy
  have hg : StronglyMeasurable fun ut : V × ℝ => C.schG ω k ut.1 ut.2 y := by
    have hs := (sch_continuous_curryComp k).comp_stronglyMeasurable (hA.prodMk (hv.prodMk hL))
    simpa only [Function.comp_def, schG] using hs
  exact ht.smul hg

theorem sch_integrable_avgHom_prod {ω : TForm V} (hω : ∀ k, StronglyMeasurable (ω k))
    (x y : V) (k : ℕ) (h : C.schP x (C.schNrm ω) y < ∞) :
    Integrable (fun ut : V × ℝ => C.tauW x ut.1 • C.schG ω k ut.1 ut.2 y)
      (C.vol.prod ((volume : Measure ℝ).restrict (Ioc 0 1))) := by
  have hm := C.sch_sm_avgHom_prod hω x y k
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  show ∫⁻ ut : V × ℝ, ‖C.tauW x ut.1 • C.schG ω k ut.1 ut.2 y‖ₑ
    ∂(C.vol.prod ((volume : Measure ℝ).restrict (Ioc 0 1))) < ∞
  rw [lintegral_prod _ hm.enorm.aemeasurable]
  let A : ℝ≥0∞ := ‖(C.frame y : V →L[ℝ] V)‖ₑ ^ k
  have hA : A < ∞ := ENNReal.pow_lt_top enorm_lt_top
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hA h)
  unfold schP
  rw [← lintegral_const_mul' _ _ hA.ne]
  refine lintegral_mono fun u => ?_
  rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hA.ne ENNReal.ofReal_ne_top)]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  rw [enorm_smul, Real.enorm_eq_ofReal (C.tauW_nonneg x u)]
  exact (mul_le_mul_right (C.sch_enorm_schG_le ω k u (Ioc_subset_Icc_self ht) y) _).trans_eq (by ring)

theorem sch_avgHom_eq_prod {ω : TForm V} (hω : ∀ k, StronglyMeasurable (ω k))
    (x y : V) (k : ℕ) (h : C.schP x (C.schNrm ω) y < ∞) :
    C.avgHom x ω k y = ∫ ut : V × ℝ, C.tauW x ut.1 • C.schG ω k ut.1 ut.2 y
      ∂(C.vol.prod ((volume : Measure ℝ).restrict (Ioc 0 1))) := by
  rw [integral_prod _ (C.sch_integrable_avgHom_prod hω x y k h)]
  simp only [avgHom, C.sch_radialAt_eq, integral_smul]

theorem sch_avgHom_add_at {ω η : TForm V} (hω : ∀ k, StronglyMeasurable (ω k))
    (hη : ∀ k, StronglyMeasurable (η k)) (x y : V)
    (h1 : C.schP x (C.schNrm ω) y < ∞) (h2 : C.schP x (C.schNrm η) y < ∞) (k : ℕ) :
    C.avgHom x (ω + η) k y = C.avgHom x ω k y + C.avgHom x η k y := by
  rw [C.sch_avgHom_eq_prod hω x y k h1, C.sch_avgHom_eq_prod hη x y k h2, ← integral_add
    (C.sch_integrable_avgHom_prod hω x y k h1) (C.sch_integrable_avgHom_prod hη x y k h2)]
  have h : Integrable (fun ut : V × ℝ => C.tauW x ut.1 • C.schG (ω + η) k ut.1 ut.2 y)
      (C.vol.prod ((volume : Measure ℝ).restrict (Ioc 0 1))) := by
    simp only [C.sch_G_add, smul_add]
    exact (C.sch_integrable_avgHom_prod hω x y k h1).add (C.sch_integrable_avgHom_prod hη x y k h2)
  calc C.avgHom x (ω + η) k y =
      ∫ ut : V × ℝ, C.tauW x ut.1 • C.schG (ω + η) k ut.1 ut.2 y
        ∂(C.vol.prod ((volume : Measure ℝ).restrict (Ioc 0 1))) := by
        rw [integral_prod _ h]
        simp only [avgHom, C.sch_radialAt_eq, integral_smul]
    _ = _ := integral_congr_ae (ae_of_all _ fun ut => by simp only [C.sch_G_add, smul_add])

def SchLocal (F : V → ℝ≥0∞) : Prop := ∀ c R, ∫⁻ z in C.schBall c R, F z ∂C.vol < ∞

theorem sch_local_chain {F : V → ℝ≥0∞} (hF : Measurable F) (hFl : C.SchLocal F)
    (j : ℕ) (xs : Fin (j + 1) → V) : C.SchLocal (C.schChain C.schP j xs F) := by
  intro c R
  let ρ := ∑ i, C.dist (xs i) c
  have hρ : ∀ i, C.dist (xs i) c ≤ ρ := fun i =>
    Finset.single_le_sum (fun k _ => C.sch_dist_nonneg _ _) (Finset.mem_univ i)
  let R' := max R (ρ + Real.sqrt 2)
  obtain ⟨D,hD,hb⟩ := C.sch_chain_bound (Or.inl rfl) j (ρ := ρ) (R := R') (le_max_right _ _)
  have hb' := hb 1 le_rfl c xs hρ F hF
  simp only [ENNReal.rpow_one] at hb'
  have hsub : C.schBall c R ⊆ C.schBall c R' := fun z hz => (show C.dist c z ≤ R from hz).trans (le_max_left _ _)
  exact ((lintegral_mono_set hsub).trans hb').trans_lt (ENNReal.mul_lt_top hD.lt_top (hFl c R'))

theorem sch_local_nrm_chain {ω : TForm V} (hω : ∀ k, StronglyMeasurable (ω k))
    (hωl : C.SchLocal (C.schNrm ω)) (j : ℕ) (xs : Fin (j + 1) → V) :
    C.SchLocal (C.schNrm (C.chain j xs ω)) := by
  intro c R
  have hN : (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ (j + 1) ≠ ∞ := ENNReal.pow_ne_top (by simp)
  refine (lintegral_mono (C.sch_nrm_chain j xs ω)).trans_lt ?_
  rw [lintegral_const_mul' _ _ hN]
  exact ENNReal.mul_lt_top hN.lt_top (C.sch_local_chain (C.sch_measurable_nrm hω) hωl j xs c R)

theorem sch_chain_add_ae {ω η : TForm V} (hω : ∀ k, StronglyMeasurable (ω k))
    (hη : ∀ k, StronglyMeasurable (η k)) (hωl : C.SchLocal (C.schNrm ω))
    (hηl : C.SchLocal (C.schNrm η)) (j : ℕ) (xs : Fin (j + 1) → V) :
    ∀ᵐ y ∂C.vol, ∀ k, C.chain j xs (ω + η) k y = (C.chain j xs ω + C.chain j xs η) k y := by
  have hsm : ∀ (j : ℕ) (xs : Fin (j + 1) → V) (Ω : TForm V),
      (∀ k, StronglyMeasurable (Ω k)) → ∀ k, StronglyMeasurable (C.chain j xs Ω k) := by
    intro j xs Ω hΩ k
    exact (C.sch_sm_chain Ω hΩ j k).comp_measurable (measurable_const.prodMk measurable_id)
  have ha : ∀ {A B : TForm V}, (∀ k, StronglyMeasurable (A k)) → (∀ k, StronglyMeasurable (B k)) →
      C.SchLocal (C.schNrm A) → C.SchLocal (C.schNrm B) → ∀ x,
      ∀ᵐ y ∂C.vol, ∀ k, C.avgHom x (A + B) k y = (C.avgHom x A + C.avgHom x B) k y := by
    intro A B hA hB hAl hBl x
    filter_upwards [C.sch_chain_ae_lt_top (C.sch_measurable_nrm hA) hAl 0 (fun _ => x),
      C.sch_chain_ae_lt_top (C.sch_measurable_nrm hB) hBl 0 (fun _ => x)] with y hy hy'
    intro k
    exact C.sch_avgHom_add_at hA hB x y hy hy' k
  induction j with
  | zero => exact ha hω hη hωl hηl _
  | succ j ih =>
    simp only [chain, Function.comp_apply]
    rw [C.sch_avgHom_congr (ih (Fin.init xs))]
    exact ha (hsm j (Fin.init xs) ω hω) (hsm j (Fin.init xs) η hη)
      (C.sch_local_nrm_chain hω hωl j (Fin.init xs)) (C.sch_local_nrm_chain hη hηl j (Fin.init xs)) _

theorem sch_epsAt_add {ω η : TForm V} (hω : ∀ k, StronglyMeasurable (ω k))
    (hη : ∀ k, StronglyMeasurable (η k)) (hωl : C.SchLocal (C.schNrm ω))
    (hηl : C.SchLocal (C.schNrm η)) (x : V) : C.epsAt x (ω + η) = C.epsAt x ω + C.epsAt x η := by
  have hint : ∀ (A : TForm V), (∀ k, StronglyMeasurable (A k)) → C.SchLocal (C.schNrm A) →
      Integrable (fun u => C.tauW x u • evalZero (A 0 u)) C.vol := by
    intro A hA hAl
    have hm : StronglyMeasurable (fun u => C.tauW x u • evalZero (A 0 u)) := by
      exact (C.sch_continuous_tauW.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.smul
        ((continuous_eval_const Fin.elim0).comp_stronglyMeasurable (hA 0))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hq := C.sch_Q_chain_lt_top (C.sch_measurable_nrm hA) hAl 0 (fun _ => x) x
    refine lt_of_le_of_lt (lintegral_mono fun u => ?_) hq
    rw [enorm_smul, Real.enorm_eq_ofReal (C.tauW_nonneg x u)]
    exact mul_le_mul_right (C.sch_enorm_evalZero_le A u) _
  unfold epsAt
  rw [← integral_add (hint ω hω hωl) (hint η hη hηl)]
  congr 1
  funext u
  simp [evalZero, smul_add]

theorem sch_wedges_at_add (j : ℕ) (xs : Fin (j + 1) → V) {ω η Ω : TForm V}
    (y : V) (h : ∀ k, Ω k y = ω k y + η k y) (k : ℕ) :
    C.wedges j xs Ω k y = C.wedges j xs ω k y + C.wedges j xs η k y := by
  induction j generalizing ω η Ω with
  | zero => exact h k
  | succ j ih =>
    simp only [wedges, Function.comp_apply]
    apply ih
    intro k
    cases k with
    | zero => exact (zero_add (0 : Alt V 0)).symm
    | succ k =>
      simp only [TForm.wedge, h]
      have e := congrFun (congrFun (TForm.wedge_add_wa (C.dtau (xs (Fin.last (j + 1)))) ω η) (k + 1)) y
      simpa only [TForm.wedge, Pi.add_apply] using e

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_constForm_add (a b : ℂ) : constForm (V := V) (a + b) = constForm a + constForm b := by
  funext k y
  cases k with
  | zero => ext v; simp [constForm]
  | succ k => exact (zero_add (0 : Alt V (k + 1))).symm

theorem sch_termE_add {ω η : TForm V} (hω : ∀ k, StronglyMeasurable (ω k))
    (hη : ∀ k, StronglyMeasurable (η k)) (hωl : C.SchLocal (C.schNrm ω))
    (hηl : C.SchLocal (C.schNrm η)) (j : ℕ) (xs : Fin (j + 1) → V) (k : ℕ) (y : V) :
    C.termE j xs (ω + η) k y = C.termE j xs ω k y + C.termE j xs η k y := by
  cases j with
  | zero => simp only [termE, C.sch_epsAt_add hω hη hωl hηl, sch_constForm_add, TForm.smulFun, Pi.add_apply, smul_add]
  | succ j =>
    have hωc : ∀ k, StronglyMeasurable (C.chain j (Fin.init xs) ω k) := fun k =>
      (C.sch_sm_chain ω hω j k).comp_measurable (measurable_const.prodMk measurable_id)
    have hηc : ∀ k, StronglyMeasurable (C.chain j (Fin.init xs) η k) := fun k =>
      (C.sch_sm_chain η hη j k).comp_measurable (measurable_const.prodMk measurable_id)
    simp only [termE, C.sch_epsAt_congr (C.sch_chain_add_ae hω hη hωl hηl j (Fin.init xs)),
      C.sch_epsAt_add hωc hηc (C.sch_local_nrm_chain hω hωl j (Fin.init xs)) (C.sch_local_nrm_chain hη hηl j (Fin.init xs)),
      sch_constForm_add, TForm.smulFun]
    rw [C.sch_wedges_at_add (j + 1) xs y (fun _ => rfl) k, smul_add]

theorem sch_Eloc_add {ω η : TForm V} (hω : ∀ k, StronglyMeasurable (ω k))
    (hη : ∀ k, StronglyMeasurable (η k)) (hωl : C.SchLocal (C.schNrm ω))
    (hηl : C.SchLocal (C.schNrm η)) : C.Eloc (ω + η) = C.Eloc ω + C.Eloc η := by
  funext k y
  simp only [Eloc, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_add (C.sch_lip_integrable_termE hω hωl j k y) (C.sch_lip_integrable_termE hη hηl j k y)]
  exact integral_congr_ae (ae_of_all _ fun xs => C.sch_termE_add hω hη hωl hηl j xs k y)

theorem sch_T_ae_finite {F : V → ℝ≥0∞} (hF : Measurable F) (hFl : C.SchLocal F)
    (j : ℕ) : ∀ᵐ y ∂C.vol, C.schT C.schP j F y < ∞ := by
  obtain ⟨E, hE, hb⟩ := C.sch_T_bound (Or.inl rfl) j
  have hN : ∀ n : ℕ, ∀ᵐ y ∂C.vol, ‖y‖ ≤ n → C.schT C.schP j F y < ∞ := by
    intro n
    set G := (C.schBall 0 (n + 2 * Real.sqrt 2)).indicator F with hG
    have hGm : Measurable G := hF.indicator (C.sch_measurableSet_ball _ _)
    have hGl : ∫⁻ z, G z ∂C.vol < ∞ := by
      rw [hG, lintegral_indicator (C.sch_measurableSet_ball _ _)]
      exact hFl _ _
    have h0 := hb 1 le_rfl G hGm
    simp only [ENNReal.rpow_one] at h0
    have hn := ae_lt_top (C.sch_measurable_T (Or.inl rfl) j hGm) (h0.trans_lt (ENNReal.mul_lt_top hE.lt_top hGl)).ne
    filter_upwards [hn] with y hy hny
    convert hy using 1
    unfold schT
    refine lintegral_congr fun xs => ?_
    by_cases hxs : xs ∈ C.schS j y (Real.sqrt 2)
    · rw [indicator_of_mem hxs, indicator_of_mem hxs]
      have hxs' : ∀ i, C.dist (xs i) (0 : V) ≤ n + Real.sqrt 2 := by
        intro i
        have ht := C.dist_triangle (xs i) y 0
        rw [C.dist_comm y 0, C.dist_zero_left] at ht
        linarith [show C.dist (xs i) y ≤ Real.sqrt 2 from hxs i]
      refine C.sch_chain_local (Or.inl rfl) j xs (R := n + 2 * Real.sqrt 2) hxs' (by ring_nf; exact le_rfl) ?_ ?_
      · intro z hz
        exact (indicator_of_mem hz F).symm
      · show C.dist (0 : V) y ≤ n + 2 * Real.sqrt 2
        rw [C.dist_zero_left]
        linarith [Real.sqrt_nonneg 2]
    · rw [indicator_of_notMem hxs, indicator_of_notMem hxs]
  filter_upwards [ae_all_iff.2 hN] with y hy
  obtain ⟨n, hn⟩ := exists_nat_ge ‖y‖
  exact hy n hn

theorem sch_termK_integrable {ω : TForm V} (hω : ∀ k, StronglyMeasurable (ω k)) (j k : ℕ) (y : V)
    (hfin : C.schT C.schP j (C.schNrm ω) y < ∞) :
    Integrable (fun xs => C.termK j xs ω k y) (Measure.pi fun _ : Fin (j + 1) => C.vol) := by
  obtain ⟨K, hK, hKb⟩ := C.sch_nrm_termK
  have hN : (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ (j + 1) ≠ ∞ := ENNReal.pow_ne_top (by simp)
  have hmap : Measurable fun xs : Fin (j + 1) → V => (xs, y) := measurable_id.prodMk measurable_const
  have hm : StronglyMeasurable fun xs : Fin (j + 1) → V => C.termK j xs ω k y := by
    simpa only [Function.comp_def] using (C.sch_sm_termK ω hω j k).comp_measurable hmap
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  let A : ℝ≥0∞ := ‖(C.frame y : V →L[ℝ] V)‖ₑ ^ k * K ^ (j + 1) * (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ (j + 1)
  have hA : A ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) (ENNReal.pow_ne_top hK)) hN
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hA.lt_top hfin)
  unfold schT
  rw [← lintegral_const_mul' _ _ hA]
  refine lintegral_mono fun xs => ?_
  refine (C.sch_enorm_le_nrm _ k y).trans ((mul_le_mul_right (hKb j xs ω y) _).trans ?_)
  by_cases hx : xs ∈ C.schS j y (Real.sqrt 2)
  · rw [indicator_of_mem hx, indicator_of_mem hx, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (C.sch_nrm_chain j xs ω y) _) _ |>.trans_eq (by ring)
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, mul_zero, mul_zero]

theorem sch_Kloc_add_ae {ω η : TForm V} (hω : ∀ k, StronglyMeasurable (ω k))
    (hη : ∀ k, StronglyMeasurable (η k)) (hωl : C.SchLocal (C.schNrm ω))
    (hηl : C.SchLocal (C.schNrm η)) :
    ∀ᵐ y ∂C.vol, ∀ k, C.Kloc (ω + η) k y = C.Kloc ω k y + C.Kloc η k y := by
  have hterm : ∀ j k : ℕ, ∀ᵐ y ∂C.vol, ∀ᵐ xs ∂(Measure.pi fun _ : Fin (j + 1) => C.vol),
      C.termK j xs (ω + η) k y = C.termK j xs ω k y + C.termK j xs η k y := by
    intro j k
    have hm : MeasurableSet {q : (Fin (j + 1) → V) × V |
        C.termK j q.1 (ω + η) k q.2 = C.termK j q.1 ω k q.2 + C.termK j q.1 η k q.2} :=
      (C.sch_sm_termK (ω + η) (fun k => (hω k).add (hη k)) j k).measurableSet_eq_fun
        ((C.sch_sm_termK ω hω j k).add (C.sch_sm_termK η hη j k))
    refine (Measure.ae_ae_comm hm).1 (ae_of_all _ fun xs => ?_)
    filter_upwards [C.sch_chain_add_ae hω hη hωl hηl j xs] with y hy
    simp only [termK, TForm.smulFun, C.sch_wedges_at_add j xs y hy, smul_add]
  filter_upwards [ae_all_iff.2 (fun j => ae_all_iff.2 (hterm j)),
    ae_all_iff.2 (C.sch_T_ae_finite (C.sch_measurable_nrm hω) hωl),
    ae_all_iff.2 (C.sch_T_ae_finite (C.sch_measurable_nrm hη) hηl)] with y hy hωy hηy
  intro k
  simp only [Kloc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := integral_congr_ae (hy j k)
  rw [he, integral_add (C.sch_termK_integrable hω j k y (hωy j)) (C.sch_termK_integrable hη j k y (hηy j))]
  exact smul_add ((-1 : ℝ) ^ j) _ _

theorem sch_locallyIntegrable_wt {s : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : V → Lam V}
    (hf : MemLp (fun A => wt s A • f A) p C.vol) : LocallyIntegrable f C.vol := by
  have he (A : V) : wt (-s) A • (wt s A • f A) = f A := by
    rw [smul_smul, wt, wt, ← Real.exp_add]
    simp
  have hm : AEStronglyMeasurable f C.vol := by
    have ht := (sch_continuous_wt (-s)).aestronglyMeasurable.smul hf.aestronglyMeasurable
    exact ht.congr (ae_of_all _ he)
  intro y
  refine ⟨Metric.ball y 1, Metric.ball_mem_nhds y one_pos, hm.restrict, ?_⟩
  have hl := (hf.locallyIntegrable hp).integrableOn_isCompact (isCompact_closedBall y 1)
  have hfin : ∫⁻ z in Metric.ball y 1, ‖wt s z • f z‖ₑ ∂C.vol < ∞ :=
    (hl.mono_set Metric.ball_subset_closedBall).2
  let A : ℝ≥0∞ := ENNReal.ofReal (Real.exp (|s| * (‖y‖ + 1)))
  show ∫⁻ z in Metric.ball y 1, ‖f z‖ₑ ∂C.vol < ∞
  have hA : A < ∞ := ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hA hfin)
  rw [← lintegral_const_mul' _ _ hA.ne]
  refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
  have hn : ‖z‖ ≤ ‖y‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith [norm_sub_norm_le z y]
  have hw : wt (-s) z ≤ Real.exp (|s| * (‖y‖ + 1)) := by
    unfold wt
    apply Real.exp_le_exp.2
    rw [neg_mul, neg_neg]
    exact (mul_le_mul_of_nonneg_right (le_abs_self s) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hn (abs_nonneg _))
  calc ‖f z‖ₑ = ‖wt (-s) z • (wt s z • f z)‖ₑ := congrArg (fun w : Lam V => ‖w‖ₑ) (he z).symm
    _ = ENNReal.ofReal (wt (-s) z) * ‖wt s z • f z‖ₑ := sch_enorm_wt_smul _ _ _
    _ ≤ A * ‖wt s z • f z‖ₑ := mul_le_mul_left (ENNReal.ofReal_le_ofReal hw) _

theorem sch_local_unfrm {f : V → Lam V} (hf : LocallyIntegrable f C.vol) : C.SchLocal (C.schNrm (C.unfrm f)) := by
  obtain ⟨K, hK, hKb⟩ := C.sch_nrm_unfrm
  intro c R
  refine (lintegral_mono (hKb f)).trans_lt ?_
  rw [lintegral_const_mul' _ _ hK]
  exact ENNReal.mul_lt_top hK.lt_top (hf.integrableOn_isCompact (C.sch_isCompact_ball c R)).2

theorem sch_Kraw_add_local {f g : V → Lam V} (hf : LocallyIntegrable f C.vol)
    (hg : LocallyIntegrable g C.vol) : C.Kraw (f + g) =ᵐ[C.vol] C.Kraw f + C.Kraw g := by
  let f' := hf.aestronglyMeasurable.mk f
  let g' := hg.aestronglyMeasurable.mk g
  have hff : f =ᵐ[C.vol] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hgg : g =ᵐ[C.vol] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hfl : LocallyIntegrable f' C.vol := (locallyIntegrable_congr hff).1 hf
  have hgl : LocallyIntegrable g' C.vol := (locallyIntegrable_congr hgg).1 hg
  have hfs : ∀ k, StronglyMeasurable (C.unfrm f' k) := C.sch_sm_unfrm hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hgs : ∀ k, StronglyMeasurable (C.unfrm g' k) := C.sch_sm_unfrm hg.aestronglyMeasurable.stronglyMeasurable_mk
  rw [C.sch_Kraw_congr_ae (hff.add hgg), C.sch_Kraw_congr_ae hff, C.sch_Kraw_congr_ae hgg, Kraw,
    C.pt_unfrm_add]
  filter_upwards [C.sch_Kloc_add_ae hfs hgs (C.sch_local_unfrm hfl) (C.sch_local_unfrm hgl)] with y hy
  change C.frmT (C.Kloc (C.unfrm f' + C.unfrm g')) y =
    C.frmT (C.Kloc (C.unfrm f')) y + C.frmT (C.Kloc (C.unfrm g')) y
  rw [← Pi.add_apply, ← C.pt_frmT_add]
  refine PiLp.ext fun k => ?_
  simp only [frmT, frm, hy, Pi.add_apply]

theorem sch_Eloc_unfrm_add_local {f g : V → Lam V} (hf : LocallyIntegrable f C.vol)
    (hg : LocallyIntegrable g C.vol) :
    C.Eloc (C.unfrm (f + g)) = C.Eloc (C.unfrm f) + C.Eloc (C.unfrm g) := by
  let f' := hf.aestronglyMeasurable.mk f
  let g' := hg.aestronglyMeasurable.mk g
  have hff : f =ᵐ[C.vol] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hgg : g =ᵐ[C.vol] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hfl : LocallyIntegrable f' C.vol := (locallyIntegrable_congr hff).1 hf
  have hgl : LocallyIntegrable g' C.vol := (locallyIntegrable_congr hgg).1 hg
  have hfs : ∀ k, StronglyMeasurable (C.unfrm f' k) := C.sch_sm_unfrm hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hgs : ∀ k, StronglyMeasurable (C.unfrm g' k) := C.sch_sm_unfrm hg.aestronglyMeasurable.stronglyMeasurable_mk
  rw [C.sch_Eloc_congr (C.sch_unfrm_congr (hff.add hgg)), C.sch_Eloc_congr (C.sch_unfrm_congr hff),
    C.sch_Eloc_congr (C.sch_unfrm_congr hgg), C.pt_unfrm_add]
  exact C.sch_Eloc_add hfs hgs (C.sch_local_unfrm hfl) (C.sch_local_unfrm hgl)

theorem sch_Kraw_add (s : ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p) {f g : V → Lam V}
    (hf : MemLp (fun A => wt s A • f A) p C.vol) (hg : MemLp (fun A => wt s A • g A) p C.vol) :
    C.Kraw (f + g) =ᵐ[C.vol] C.Kraw f + C.Kraw g := by
  exact C.sch_Kraw_add_local (C.sch_locallyIntegrable_wt hp hf) (C.sch_locallyIntegrable_wt hp hg)

theorem sch_Kraw_smul (c : ℂ) (f : V → Lam V) : C.Kraw (c • f) = c • C.Kraw f := by
  simp only [Kraw, C.pt_unfrm_smul, C.sch_Kloc_smul, C.pt_frmT_smul]

theorem sch_Eraw_add (s : ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p) {f g : V → Lam V}
    (hf : MemLp (fun A => wt s A • f A) p C.vol) (hg : MemLp (fun A => wt s A • g A) p C.vol) :
    C.Eraw (f + g) = C.Eraw f + C.Eraw g := by
  simp only [Eraw, C.sch_Eloc_unfrm_add_local (C.sch_locallyIntegrable_wt hp hf) (C.sch_locallyIntegrable_wt hp hg), C.pt_frmT_add]

theorem sch_Eraw_smul (c : ℂ) (f : V → Lam V) : C.Eraw (c • f) = c • C.Eraw f := by
  simp only [Eraw, C.pt_unfrm_smul, C.sch_Eloc_smul, C.pt_frmT_smul]

theorem sch_E0raw_add (s : ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p) {f g : V → Lam V}
    (hf : MemLp (fun A => wt s A • f A) p C.vol) (hg : MemLp (fun A => wt s A • g A) p C.vol) :
    C.E0raw (f + g) = C.E0raw f + C.E0raw g := by
  simp [E0raw, C.sch_Eloc_unfrm_add_local (C.sch_locallyIntegrable_wt hp hf) (C.sch_locallyIntegrable_wt hp hg), evalZero]

theorem sch_E0raw_smul (c : ℂ) (f : V → Lam V) : C.E0raw (c • f) = c • C.E0raw f := by
  simp [E0raw, C.pt_unfrm_smul, C.sch_Eloc_smul, evalZero]

end Chart

end Bost.Lafforgue
