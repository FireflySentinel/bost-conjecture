module

public import Bost.Lafforgue.Poincare.BoundsPos

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem sch_norm_piLp_le_sum {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, SeminormedAddCommGroup (β i)] (x : PiLp 2 β) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  have h1 := PiLp.norm_sq_eq_of_L2 β x
  have h2 : ∑ i, ‖x i‖ ^ 2 ≤ (∑ i, ‖x i‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
  have h3 : 0 ≤ ∑ i, ‖x i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  nlinarith [norm_nonneg x]

theorem sch_enorm_clm_integral_le {α E F : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (G : α → E) :
    ‖L (∫ a, G a ∂μ)‖ₑ ≤ ∫⁻ a, ‖L (G a)‖ₑ ∂μ := by
  by_cases hG : Integrable G μ
  · rw [← L.integral_comp_comm hG]
    exact enorm_integral_le_lintegral_enorm _
  · rw [integral_undef hG, map_zero, enorm_zero]
    exact zero_le

theorem sch_enorm_zero {E : Type*} [SeminormedAddGroup E] : ‖(0 : E)‖ₑ = 0 := by
  rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]

theorem sch_zero_compCLM {k : ℕ} (L : V →L[ℝ] V) :
    (0 : Alt V k).compContinuousLinearMap L = 0 := by
  ext v
  simp

theorem sch_compCLM_compCLM {k : ℕ} (A : Alt V k) (f g : V →L[ℝ] V) :
    (A.compContinuousLinearMap f).compContinuousLinearMap g =
      A.compContinuousLinearMap (f.comp g) := by
  ext v
  rfl

theorem sch_enorm_compCLM_le {k : ℕ} (A : Alt V k) (L : V →L[ℝ] V) :
    ‖A.compContinuousLinearMap L‖ₑ ≤ ‖A‖ₑ * ‖L‖ₑ ^ k := by
  have h := A.norm_compContinuousLinearMap_le L
  rw [Fintype.card_fin] at h
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

theorem sch_wedge1_compCLM {k : ℕ} (a : V →L[ℝ] ℝ) (η : Alt V k) (L : V →L[ℝ] V) :
    (wedge1 a η).compContinuousLinearMap L =
      wedge1 (a.comp L) (η.compContinuousLinearMap L) := by
  ext v
  simp [wedge1, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rfl

theorem sch_natCast_add_one_eq_ofReal (k : ℕ) : (k + 1 : ℝ≥0∞) = ENNReal.ofReal (k + 1) := by
  rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
    ENNReal.ofReal_one]

theorem sch_enorm_wedge1_le {k : ℕ} (a : V →L[ℝ] ℝ) (η : Alt V k) :
    ‖wedge1 a η‖ₑ ≤ (k + 1 : ℝ≥0∞) * ‖a‖ₑ * ‖η‖ₑ := by
  have h := ContinuousAlternatingMap.norm_alternatizeUncurryFin_le (a.smulRight η)
  rw [ContinuousLinearMap.norm_smulRight_apply] at h
  simp only [wedge1, ← ofReal_norm]
  rw [sch_natCast_add_one_eq_ofReal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by simpa [mul_assoc] using h)

variable [FiniteDimensional ℝ V]

theorem sch_alt_eq_zero {k : ℕ} (hk : Module.finrank ℝ V < k) (a : Alt V k) : a = 0 := by
  ext v
  have hv : ¬LinearIndependent ℝ v := fun h => by
    have := h.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  simpa using a.toAlternatingMap.map_linearDependent v hv

theorem sch_toFib_bound (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ η : Alt V k, ‖toFib V k η‖ ≤ K * ‖η‖ := by
  have : FiniteDimensional ℂ (Alt V k) := LinearEquiv.finiteDimensional (toFib V k).symm
  exact ⟨_, (LinearMap.toContinuousLinearMap (toFib V k : Alt V k →ₗ[ℂ] Fib V k)).opNorm_nonneg,
    fun η => (LinearMap.toContinuousLinearMap (toFib V k : Alt V k →ₗ[ℂ] Fib V k)).le_opNorm η⟩

theorem sch_toFib_symm_bound (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fib V k, ‖(toFib V k).symm x‖ ≤ K * ‖x‖ :=
  ⟨_, (LinearMap.toContinuousLinearMap ((toFib V k).symm : Fib V k →ₗ[ℂ] Alt V k)).opNorm_nonneg,
    fun x => (LinearMap.toContinuousLinearMap ((toFib V k).symm : Fib V k →ₗ[ℂ] Alt V k)).le_opNorm x⟩

variable [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def schNrm (ω : TForm V) (z : V) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (Module.finrank ℝ V + 1),
    ‖(ω k z).compContinuousLinearMap ((C.frame z).symm : V →L[ℝ] V)‖ₑ

theorem sch_measurable_nrm {ω : TForm V} (hω : ∀ k, StronglyMeasurable (ω k)) :
    Measurable (C.schNrm ω) := by
  unfold schNrm
  refine Finset.measurable_sum _ fun k _ => ?_
  have hc : Continuous fun p : Alt V k × (V →L[ℝ] V) =>
      ContinuousAlternatingMap.compContinuousLinearMapCLM p.2 p.1 :=
    (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp continuous_snd).clm_apply
      continuous_fst
  exact (hc.comp_stronglyMeasurable
    ((hω k).prodMk C.sch_continuous_frame_symm.stronglyMeasurable)).enorm

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_compCLM_frame {k : ℕ} (A : Alt V k) (y : V) :
    (A.compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)).compContinuousLinearMap
      (C.frame y : V →L[ℝ] V) = A := by
  ext v
  simp [Function.comp_def]

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_compCLM_frame' {k : ℕ} (A : Alt V k) (y : V) :
    (A.compContinuousLinearMap (C.frame y : V →L[ℝ] V)).compContinuousLinearMap
      ((C.frame y).symm : V →L[ℝ] V) = A := by
  ext v
  simp [Function.comp_def]

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_term_le_nrm (η : TForm V) {k : ℕ} (hk : k < Module.finrank ℝ V + 1) (y : V) :
    ‖(η k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ ≤ C.schNrm η y :=
  Finset.single_le_sum
    (f := fun k => ‖(η k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ)
    (fun _ _ => zero_le) (Finset.mem_range.2 hk)

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_enorm_le_nrm (η : TForm V) (k : ℕ) (y : V) :
    ‖η k y‖ₑ ≤ ‖(C.frame y : V →L[ℝ] V)‖ₑ ^ k * C.schNrm η y := by
  by_cases hk : k < Module.finrank ℝ V + 1
  · calc ‖η k y‖ₑ = ‖((η k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)).compContinuousLinearMap
            (C.frame y : V →L[ℝ] V)‖ₑ := by rw [C.sch_compCLM_frame]
      _ ≤ ‖(η k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ *
            ‖(C.frame y : V →L[ℝ] V)‖ₑ ^ k := sch_enorm_compCLM_le _ _
      _ ≤ C.schNrm η y * ‖(C.frame y : V →L[ℝ] V)‖ₑ ^ k := by
          gcongr
          exact C.sch_term_le_nrm η hk y
      _ = _ := mul_comm _ _
  · rw [sch_alt_eq_zero (by omega) (η k y), sch_enorm_zero]
    exact zero_le

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_enorm_schG_frame (ω : TForm V) (k : ℕ) (u : V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (y : V) :
    ‖(C.schG ω k u t y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ ≤
      ENNReal.ofReal (C.dist u y) * C.schNrm ω (C.geod u t y) := by
  set z := C.geod u t y with hz
  by_cases hk : k + 1 < Module.finrank ℝ V + 1
  · set A' := (ω (k + 1) z).compContinuousLinearMap ((C.frame z).symm : V →L[ℝ] V) with hA'
    set w := fderiv ℝ (fun s => C.geod u s y) t 1 with hw
    set D := fderiv ℝ (fun y => C.geod u t y) y with hD
    have hA : ω (k + 1) z = A'.compContinuousLinearMap (C.frame z : V →L[ℝ] V) :=
      (C.sch_compCLM_frame _ z).symm
    have key : (C.schG ω k u t y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V) =
        (A'.curryLeft (C.frame z w)).compContinuousLinearMap
          ((C.frame z : V →L[ℝ] V).comp (D.comp ((C.frame y).symm : V →L[ℝ] V))) := by
      simp only [schG]
      rw [← hz, ← hw, ← hD, hA, ContinuousAlternatingMap.curryLeft_compContinuousLinearMap,
        sch_compCLM_compCLM, sch_compCLM_compCLM]
      rfl
    have h1 : ‖A'.curryLeft (C.frame z w)‖ ≤ ‖A'‖ * C.dist u y := by
      calc ‖A'.curryLeft (C.frame z w)‖ ≤ ‖A'.curryLeft‖ * ‖C.frame z w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖A'‖ * C.dist u y := by
          rw [ContinuousAlternatingMap.norm_curryLeft, hz, hw, C.norm_frame_deriv_geod]
    have h2 : ‖(C.frame z : V →L[ℝ] V).comp (D.comp ((C.frame y).symm : V →L[ℝ] V))‖ ≤ 1 :=
      (C.norm_frame_fderiv_geod_le u y t ht).trans ht.2
    have h3 : ‖(C.schG ω k u t y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ ≤
        C.dist u y * ‖A'‖ := by
      rw [key]
      refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Fintype.card_fin]
      calc ‖A'.curryLeft (C.frame z w)‖ *
            ‖(C.frame z : V →L[ℝ] V).comp (D.comp ((C.frame y).symm : V →L[ℝ] V))‖ ^ k
          ≤ (‖A'‖ * C.dist u y) * 1 :=
            mul_le_mul h1 (pow_le_one₀ (norm_nonneg _) h2) (by positivity)
              (mul_nonneg (norm_nonneg _) (C.sch_dist_nonneg u y))
        _ = C.dist u y * ‖A'‖ := by ring
    calc ‖(C.schG ω k u t y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ
        ≤ ENNReal.ofReal (C.dist u y) * ‖A'‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (C.sch_dist_nonneg u y)]
          exact ENNReal.ofReal_le_ofReal h3
      _ ≤ ENNReal.ofReal (C.dist u y) * C.schNrm ω z := by
          gcongr
          exact C.sch_term_le_nrm ω hk z
  · have h0 : ω (k + 1) z = 0 := sch_alt_eq_zero (by omega) _
    have : C.schG ω k u t y = 0 := by
      simp only [schG]
      rw [← hz, h0]
      ext v
      simp
    rw [this, sch_zero_compCLM, sch_enorm_zero]
    exact zero_le

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_enorm_schG_le (ω : TForm V) (k : ℕ) (u : V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (y : V) :
    ‖C.schG ω k u t y‖ₑ ≤
      ‖(C.frame y : V →L[ℝ] V)‖ₑ ^ k * (ENNReal.ofReal (C.dist u y) * C.schNrm ω (C.geod u t y)) := by
  calc ‖C.schG ω k u t y‖ₑ = ‖((C.schG ω k u t y).compContinuousLinearMap
          ((C.frame y).symm : V →L[ℝ] V)).compContinuousLinearMap (C.frame y : V →L[ℝ] V)‖ₑ := by
        rw [C.sch_compCLM_frame]
    _ ≤ ‖(C.schG ω k u t y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ *
          ‖(C.frame y : V →L[ℝ] V)‖ₑ ^ k := sch_enorm_compCLM_le _ _
    _ ≤ (ENNReal.ofReal (C.dist u y) * C.schNrm ω (C.geod u t y)) *
          ‖(C.frame y : V →L[ℝ] V)‖ₑ ^ k := by
        gcongr
        exact C.sch_enorm_schG_frame ω k u ht y
    _ = _ := mul_comm _ _

theorem sch_fr_P_mono (x : V) {F G : V → ℝ≥0∞} (h : ∀ z, F z ≤ G z) (y : V) :
    C.schP x F y ≤ C.schP x G y := by
  unfold schP
  exact lintegral_mono fun u =>
    mul_le_mul_right (lintegral_mono fun t => mul_le_mul_right (h _) _) _

theorem sch_fr_P_const_mul (x : V) {c : ℝ≥0∞} (hc : c ≠ ∞) (F : V → ℝ≥0∞) (y : V) :
    C.schP x (fun z => c * F z) y = c * C.schP x F y := by
  unfold schP
  have hin : ∀ u, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (C.dist u y) * (c * F (C.geod u t y))) =
      c * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (C.dist u y) * F (C.geod u t y) := fun u => by
    rw [← lintegral_const_mul' _ _ hc]
    congr 1
    ext t
    ring
  simp_rw [hin]
  rw [← lintegral_const_mul' _ _ hc]
  congr 1
  ext u
  ring

theorem sch_fr_Q_mono (x : V) {F G : V → ℝ≥0∞} (h : ∀ z, F z ≤ G z) (y : V) :
    C.schQ x F y ≤ C.schQ x G y := by
  unfold schQ
  exact lintegral_mono fun u => mul_le_mul_right (h _) _

theorem sch_fr_Q_const_mul (x : V) {c : ℝ≥0∞} (hc : c ≠ ∞) (F : V → ℝ≥0∞) (y : V) :
    C.schQ x (fun z => c * F z) y = c * C.schQ x F y := by
  unfold schQ
  rw [← lintegral_const_mul' _ _ hc]
  congr 1
  ext u
  ring

theorem sch_enorm_frame_avgHom_le (x : V) (ω : TForm V) (k : ℕ) (y : V) :
    ‖(C.avgHom x ω k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ ≤
      C.schP x (C.schNrm ω) y := by
  set Φ := ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin k) (F := ℂ)
    ((C.frame y).symm : V →L[ℝ] V) with hΦ
  have hrad : ∀ u, ‖Φ (C.radialAt u ω k y)‖ₑ ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (C.dist u y) * C.schNrm ω (C.geod u t y) := by
    intro u
    rw [C.sch_radialAt_eq]
    refine (sch_enorm_clm_integral_le _ Φ _).trans ?_
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    exact C.sch_enorm_schG_frame ω k u (Ioc_subset_Icc_self ht) y
  calc ‖(C.avgHom x ω k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ
      = ‖Φ (∫ u, C.tauW x u • C.radialAt u ω k y ∂C.vol)‖ₑ := rfl
    _ ≤ ∫⁻ u, ‖Φ (C.tauW x u • C.radialAt u ω k y)‖ₑ ∂C.vol := sch_enorm_clm_integral_le _ Φ _
    _ ≤ C.schP x (C.schNrm ω) y := by
      unfold schP
      refine lintegral_mono fun u => ?_
      rw [map_smul, enorm_smul, Real.enorm_eq_ofReal (C.tauW_nonneg x u)]
      gcongr
      exact hrad u

theorem sch_nrm_avgHom (x : V) (ω : TForm V) (y : V) :
    C.schNrm (C.avgHom x ω) y ≤ (Module.finrank ℝ V + 1 : ℝ≥0∞) * C.schP x (C.schNrm ω) y := by
  unfold schNrm
  calc ∑ k ∈ Finset.range (Module.finrank ℝ V + 1),
        ‖(C.avgHom x ω k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ
      ≤ ∑ k ∈ Finset.range (Module.finrank ℝ V + 1), C.schP x (C.schNrm ω) y :=
        Finset.sum_le_sum fun k _ => C.sch_enorm_frame_avgHom_le x ω k y
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rfl

theorem sch_nrm_chain (j : ℕ) (xs : Fin (j + 1) → V) (ω : TForm V) (y : V) :
    C.schNrm (C.chain j xs ω) y ≤
      (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ (j + 1) * C.schChain C.schP j xs (C.schNrm ω) y := by
  induction j generalizing y with
  | zero =>
    simpa [chain, schChain] using C.sch_nrm_avgHom (xs 0) ω y
  | succ j ih =>
    have hN : (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ (j + 1) ≠ ∞ :=
      ENNReal.pow_ne_top (by simp)
    calc C.schNrm (C.chain (j + 1) xs ω) y
        = C.schNrm (C.avgHom (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) ω)) y := rfl
      _ ≤ (Module.finrank ℝ V + 1 : ℝ≥0∞) *
            C.schP (xs (Fin.last (j + 1))) (C.schNrm (C.chain j (Fin.init xs) ω)) y :=
          C.sch_nrm_avgHom _ _ y
      _ ≤ (Module.finrank ℝ V + 1 : ℝ≥0∞) *
            C.schP (xs (Fin.last (j + 1))) (fun z => (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ (j + 1) *
              C.schChain C.schP j (Fin.init xs) (C.schNrm ω) z) y := by
          gcongr
          exact C.sch_fr_P_mono _ (fun z => ih (Fin.init xs) z) y
      _ = (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ (j + 1 + 1) *
            C.schChain C.schP (j + 1) xs (C.schNrm ω) y := by
          rw [C.sch_fr_P_const_mul _ hN]
          simp only [schChain]
          ring

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_enorm_evalZero_le (ω : TForm V) (u : V) : ‖evalZero (ω 0 u)‖ₑ ≤ C.schNrm ω u := by
  refine le_trans ?_ (C.sch_term_le_nrm ω (k := 0) (by omega) u)
  have h : evalZero (ω 0 u) =
      ((ω 0 u).compContinuousLinearMap ((C.frame u).symm : V →L[ℝ] V)) Fin.elim0 := by
    simp only [evalZero, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact i.elim0
  rw [h]
  have := ContinuousAlternatingMap.le_opNorm
    ((ω 0 u).compContinuousLinearMap ((C.frame u).symm : V →L[ℝ] V)) Fin.elim0
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal this

theorem sch_enorm_epsAt (x : V) (ω : TForm V) (y : V) :
    ‖C.epsAt x ω‖ₑ ≤ C.schQ x (C.schNrm ω) y := by
  unfold epsAt schQ
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun u => ?_)
  rw [enorm_smul, Real.enorm_eq_ofReal (C.tauW_nonneg x u)]
  gcongr
  exact C.sch_enorm_evalZero_le ω u

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_enorm_evalZero (ω : TForm V) : ‖evalZero (ω 0 0)‖ₑ ≤ C.schNrm ω 0 :=
  C.sch_enorm_evalZero_le ω 0

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_nrm_smulFun (f : V → ℝ) (ω : TForm V) (y : V) :
    C.schNrm (TForm.smulFun f ω) y = ‖f y‖ₑ * C.schNrm ω y := by
  unfold schNrm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (TForm.smulFun f ω k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V) =
      f y • (ω k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V) := by
    ext v
    simp [TForm.smulFun]
  rw [this, enorm_smul]

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_nrm_constForm (c : ℂ) (y : V) : C.schNrm (constForm c) y ≤ ‖c‖ₑ := by
  unfold schNrm
  rw [Finset.sum_range_succ']
  have h0 : ∀ k ∈ Finset.range (Module.finrank ℝ V),
      ‖((constForm c : TForm V) (k + 1) y).compContinuousLinearMap
        ((C.frame y).symm : V →L[ℝ] V)‖ₑ = 0 := by
    intro k _
    rw [show (constForm c : TForm V) (k + 1) y = 0 from rfl, sch_zero_compCLM, sch_enorm_zero]
  rw [Finset.sum_eq_zero h0, zero_add]
  have : ((constForm c : TForm V) 0 y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V) =
      ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c := by
    ext v
    simp [constForm]
  rw [this, ← ofReal_norm, ← ofReal_norm,
    ContinuousAlternatingMap.norm_constOfIsEmpty]

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_nrm_wedge (α : V → V →L[ℝ] ℝ) (ω : TForm V) (y : V) :
    C.schNrm (TForm.wedge α ω) y ≤
      (Module.finrank ℝ V + 1 : ℝ≥0∞) * ‖(α y).comp ((C.frame y).symm : V →L[ℝ] V)‖ₑ *
        C.schNrm ω y := by
  set n := Module.finrank ℝ V
  set Fy := ((C.frame y).symm : V →L[ℝ] V)
  unfold schNrm
  rw [Finset.sum_range_succ']
  have h0 : ((TForm.wedge α ω) 0 y).compContinuousLinearMap Fy = 0 := by
    ext v
    simp [TForm.wedge]
  rw [h0, sch_enorm_zero, add_zero]
  calc ∑ k ∈ Finset.range n, ‖((TForm.wedge α ω) (k + 1) y).compContinuousLinearMap Fy‖ₑ
      ≤ ∑ k ∈ Finset.range n, (n + 1 : ℝ≥0∞) * ‖(α y).comp Fy‖ₑ *
          ‖(ω k y).compContinuousLinearMap Fy‖ₑ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k < n := Finset.mem_range.1 hk
        change ‖(wedge1 (α y) (ω k y)).compContinuousLinearMap Fy‖ₑ ≤ _
        rw [sch_wedge1_compCLM]
        refine (sch_enorm_wedge1_le _ _).trans ?_
        gcongr
    _ = (n + 1 : ℝ≥0∞) * ‖(α y).comp Fy‖ₑ *
          ∑ k ∈ Finset.range n, ‖(ω k y).compContinuousLinearMap Fy‖ₑ := by
        rw [Finset.mul_sum]
    _ ≤ (n + 1 : ℝ≥0∞) * ‖(α y).comp Fy‖ₑ *
          ∑ k ∈ Finset.range (n + 1), ‖(ω k y).compContinuousLinearMap Fy‖ₑ := by
        exact mul_le_mul_right
          (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.le_succ n))) _

theorem sch_wedges_bound : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j : ℕ) (xs : Fin (j + 1) → V) (η : TForm V)
    (y : V), C.schNrm (C.wedges j xs η) y ≤ B ^ j * C.schNrm η y := by
  obtain ⟨Cb, hCb0, hCb⟩ := C.sch_dtau_frame_le
  refine ⟨(Module.finrank ℝ V + 1 : ℝ≥0∞) * ENNReal.ofReal Cb,
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top, fun j => ?_⟩
  induction j with
  | zero => intro xs η y; simp [wedges]
  | succ j ih =>
    intro xs η y
    calc C.schNrm (C.wedges (j + 1) xs η) y
        = C.schNrm (C.wedges j (Fin.init xs) (TForm.wedge (C.dtau (xs (Fin.last (j + 1)))) η)) y :=
          rfl
      _ ≤ ((Module.finrank ℝ V + 1 : ℝ≥0∞) * ENNReal.ofReal Cb) ^ j *
            C.schNrm (TForm.wedge (C.dtau (xs (Fin.last (j + 1)))) η) y := ih _ _ _
      _ ≤ ((Module.finrank ℝ V + 1 : ℝ≥0∞) * ENNReal.ofReal Cb) ^ j *
            ((Module.finrank ℝ V + 1 : ℝ≥0∞) * ENNReal.ofReal Cb * C.schNrm η y) := by
          gcongr
          refine (C.sch_nrm_wedge _ η y).trans ?_
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hCb _ _)
      _ = _ := by ring

theorem sch_wedges_zero (j : ℕ) : ∀ (xs : Fin (j + 1) → V) (η : TForm V) (y : V),
    (∃ i : Fin (j + 1), i ≠ 0 ∧ Real.sqrt 2 < C.dist (xs i) y) →
    C.schNrm (C.wedges j xs η) y = 0 := by
  obtain ⟨B, -, hB⟩ := C.sch_wedges_bound
  induction j with
  | zero =>
    rintro xs η y ⟨i, hi, -⟩
    exact absurd (Fin.ext (Nat.lt_one_iff.1 i.isLt)) hi
  | succ j ih =>
    rintro xs η y ⟨i, hi, hd⟩
    change C.schNrm (C.wedges j (Fin.init xs)
      (TForm.wedge (C.dtau (xs (Fin.last (j + 1)))) η)) y = 0
    by_cases hil : i = Fin.last (j + 1)
    · subst hil
      have hz : C.schNrm (TForm.wedge (C.dtau (xs (Fin.last (j + 1)))) η) y = 0 := by
        refine le_antisymm ((C.sch_nrm_wedge _ η y).trans ?_) (zero_le)
        rw [C.sch_dtau_eq_zero _ _ hd, ContinuousLinearMap.zero_comp, sch_enorm_zero, mul_zero,
          zero_mul]
      refine le_antisymm ((hB j _ _ y).trans ?_) (zero_le)
      rw [hz, mul_zero]
    · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hil
      exact ih (Fin.init xs) _ y ⟨i', fun h0 => hi (by rw [h0, Fin.castSucc_zero]), hd⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_dist_lt_of_not_mem_S {j : ℕ} {xs : Fin (j + 1) → V} {y : V}
    (h : xs ∉ C.schS j y (Real.sqrt 2)) : ∃ i, Real.sqrt 2 < C.dist (xs i) y := by
  by_contra hc
  exact h fun i => not_lt.1 fun hi => hc ⟨i, hi⟩

theorem sch_enorm_tauW_le_of_dist (x y : V) (h : Real.sqrt 2 < C.dist x y) :
    ‖C.tauW x y‖ₑ = 0 := by
  have h0 : C.tauW x y = 0 := by
    by_contra hne
    exact absurd (C.sch_dist_le_of_tauW_ne x y hne) (not_le.2 h)
  rw [h0, Real.enorm_eq_ofReal le_rfl, ENNReal.ofReal_zero]

theorem sch_enorm_tauW_le : ∃ Ct : ℝ≥0∞, Ct ≠ ∞ ∧ ∀ x y, ‖C.tauW x y‖ₑ ≤ Ct := by
  obtain ⟨Ct, -, hCt⟩ := C.sch_tauW_le
  refine ⟨ENNReal.ofReal Ct, ENNReal.ofReal_ne_top, fun x y => ?_⟩
  rw [Real.enorm_eq_ofReal (C.tauW_nonneg x y)]
  exact ENNReal.ofReal_le_ofReal (hCt x y)

theorem sch_nrm_termK : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (j : ℕ) (xs : Fin (j + 1) → V) (ω : TForm V) (y : V),
    C.schNrm (C.termK j xs ω) y ≤
      K ^ (j + 1) * (C.schS j y (Real.sqrt 2)).indicator
        (fun xs => C.schNrm (C.chain j xs ω) y) xs := by
  obtain ⟨B, hB, hBb⟩ := C.sch_wedges_bound
  obtain ⟨Ct, hCt, hCtb⟩ := C.sch_enorm_tauW_le
  refine ⟨Ct + B, ENNReal.add_ne_top.2 ⟨hCt, hB⟩, fun j xs ω y => ?_⟩
  have heq : C.schNrm (C.termK j xs ω) y =
      ‖C.tauW (xs 0) y‖ₑ * C.schNrm (C.wedges j xs (C.chain j xs ω)) y :=
    C.sch_nrm_smulFun _ _ y
  by_cases hS : xs ∈ C.schS j y (Real.sqrt 2)
  · rw [Set.indicator_of_mem hS, heq, pow_succ', mul_assoc]
    exact mul_le_mul' ((hCtb _ _).trans le_self_add)
      ((hBb j xs _ y).trans (mul_le_mul_left (pow_le_pow_left₀ zero_le le_add_self _) _))
  · rw [heq]
    obtain ⟨i, hi⟩ := C.sch_dist_lt_of_not_mem_S hS
    by_cases hi0 : i = 0
    · subst hi0
      rw [C.sch_enorm_tauW_le_of_dist _ _ hi, zero_mul]
      exact zero_le
    · rw [C.sch_wedges_zero j xs _ y ⟨i, hi0, hi⟩, mul_zero]
      exact zero_le

theorem sch_nrm_termE : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (j : ℕ) (xs : Fin (j + 1) → V) (ω : TForm V) (y : V),
    C.schNrm (C.termE j xs ω) y ≤
      K ^ (j + 1) * (C.schS j y (Real.sqrt 2)).indicator
        (fun xs => C.schChain C.schQ j xs (C.schNrm ω) y) xs := by
  obtain ⟨B, hB, hBb⟩ := C.sch_wedges_bound
  obtain ⟨Ct, hCt, hCtb⟩ := C.sch_enorm_tauW_le
  set N : ℝ≥0∞ := (Module.finrank ℝ V + 1 : ℝ≥0∞)
  have hN : N ≠ ∞ := by simp [N]
  refine ⟨Ct + B * N, ENNReal.add_ne_top.2 ⟨hCt, ENNReal.mul_ne_top hB hN⟩,
    fun j xs ω y => ?_⟩
  by_cases hS : xs ∈ C.schS j y (Real.sqrt 2)
  · rw [Set.indicator_of_mem hS]
    cases j with
    | zero =>
      change C.schNrm (TForm.smulFun (C.tauW (xs 0)) (constForm (C.epsAt (xs 0) ω))) y ≤ _
      rw [C.sch_nrm_smulFun, pow_one]
      gcongr
      · exact (hCtb _ _).trans le_self_add
      · exact (C.sch_nrm_constForm _ y).trans (C.sch_enorm_epsAt _ _ y)
    | succ j =>
      change C.schNrm (TForm.smulFun (C.tauW (xs 0)) (C.wedges (j + 1) xs
        (constForm (C.epsAt (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) ω))))) y ≤ _
      rw [C.sch_nrm_smulFun]
      have hNj : N ^ (j + 1) ≠ ∞ := ENNReal.pow_ne_top hN
      calc ‖C.tauW (xs 0) y‖ₑ * C.schNrm (C.wedges (j + 1) xs
            (constForm (C.epsAt (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) ω)))) y
          ≤ (Ct + B * N) * (B ^ (j + 1) * (N ^ (j + 1) *
              C.schChain C.schQ (j + 1) xs (C.schNrm ω) y)) := by
            gcongr
            · exact (hCtb _ _).trans le_self_add
            refine (hBb _ _ _ y).trans ?_
            gcongr
            refine (C.sch_nrm_constForm _ y).trans ((C.sch_enorm_epsAt _ _ y).trans ?_)
            calc C.schQ (xs (Fin.last (j + 1))) (C.schNrm (C.chain j (Fin.init xs) ω)) y
                ≤ C.schQ (xs (Fin.last (j + 1))) (fun z => N ^ (j + 1) *
                    C.schChain C.schP j (Fin.init xs) (C.schNrm ω) z) y :=
                  C.sch_fr_Q_mono _ (fun z => C.sch_nrm_chain j (Fin.init xs) ω z) y
              _ = N ^ (j + 1) * C.schChain C.schQ (j + 1) xs (C.schNrm ω) y := by
                  rw [C.sch_fr_Q_const_mul _ hNj]
                  rfl
        _ = (Ct + B * N) * (B * N) ^ (j + 1) *
              C.schChain C.schQ (j + 1) xs (C.schNrm ω) y := by
            rw [mul_pow, mul_assoc, mul_assoc (B ^ (j + 1))]
        _ ≤ (Ct + B * N) * (Ct + B * N) ^ (j + 1) *
              C.schChain C.schQ (j + 1) xs (C.schNrm ω) y := by
            gcongr
            exact le_add_self
        _ = (Ct + B * N) ^ (j + 1 + 1) * C.schChain C.schQ (j + 1) xs (C.schNrm ω) y := by
            ring
  · obtain ⟨i, hi⟩ := C.sch_dist_lt_of_not_mem_S hS
    have hz : C.schNrm (C.termE j xs ω) y = 0 := by
      cases j with
      | zero =>
        change C.schNrm (TForm.smulFun (C.tauW (xs 0)) (constForm (C.epsAt (xs 0) ω))) y = 0
        rw [C.sch_nrm_smulFun]
        have : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
        subst this
        rw [C.sch_enorm_tauW_le_of_dist _ _ hi, zero_mul]
      | succ j =>
        change C.schNrm (TForm.smulFun (C.tauW (xs 0)) (C.wedges (j + 1) xs
          (constForm (C.epsAt (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) ω))))) y = 0
        rw [C.sch_nrm_smulFun]
        by_cases hi0 : i = 0
        · subst hi0
          rw [C.sch_enorm_tauW_le_of_dist _ _ hi, zero_mul]
        · rw [C.sch_wedges_zero (j + 1) xs _ y ⟨i, hi0, hi⟩, mul_zero]
    rw [hz]
    exact zero_le

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_enorm_frame_sum_le {k : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ) (X : ι → Alt V k)
    (y : V) (hc : ∀ i, ‖c i‖ = 1) :
    ‖(∑ i ∈ s, c i • X i).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ ≤
      ∑ i ∈ s, ‖(X i).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ := by
  set Φ := ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin k) (F := ℂ)
    ((C.frame y).symm : V →L[ℝ] V)
  change ‖Φ (∑ i ∈ s, c i • X i)‖ₑ ≤ ∑ i ∈ s, ‖Φ (X i)‖ₑ
  rw [map_sum]
  refine (enorm_sum_le s fun i => Φ (c i • X i)).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, enorm_smul, ← ofReal_norm (c i), hc, ENNReal.ofReal_one, one_mul]

theorem sch_lintegral_indicator_mul {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (g : α → ℝ≥0∞) :
    ∫⁻ x, S.indicator (fun x => c * g x) x ∂μ = c * ∫⁻ x, S.indicator g x ∂μ := by
  rw [← lintegral_const_mul' _ _ hc]
  congr 1
  ext x
  by_cases hx : x ∈ S <;> simp [hx]

theorem sch_sum_pow_le (N : ℕ) (a : ℝ≥0∞) (T : ℕ → ℝ≥0∞) :
    ∑ j ∈ Finset.range (N + 1), a ^ (j + 1) * T j ≤
      (a + 1) ^ (N + 1) * ∑ j ∈ Finset.range (N + 1), T j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => mul_le_mul_left ?_ _
  calc a ^ (j + 1) ≤ (a + 1) ^ (j + 1) := pow_le_pow_left₀ zero_le le_self_add _
    _ ≤ (a + 1) ^ (N + 1) :=
      pow_le_pow_right₀ le_add_self (by have := Finset.mem_range.1 hj; omega)

theorem sch_nrm_Kloc : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (ω : TForm V) (y : V),
    C.schNrm (C.Kloc ω) y ≤
      K * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), C.schT C.schP j (C.schNrm ω) y := by
  obtain ⟨K, hK, hKb⟩ := C.sch_nrm_termK
  set N : ℝ≥0∞ := (Module.finrank ℝ V + 1 : ℝ≥0∞)
  have hN : N ≠ ∞ := by simp [N]
  refine ⟨N * (K * N + 1) ^ (Module.finrank ℝ V + 1),
    ENNReal.mul_ne_top hN (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hK hN,
      ENNReal.one_ne_top⟩)), fun ω y => ?_⟩
  have hterm : ∀ j : ℕ, ∫⁻ xs, C.schNrm (C.termK j xs ω) y
      ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) ≤ (K * N) ^ (j + 1) * C.schT C.schP j (C.schNrm ω) y := by
    intro j
    have hKj : K ^ (j + 1) ≠ ∞ := ENNReal.pow_ne_top hK
    have hNj : N ^ (j + 1) ≠ ∞ := ENNReal.pow_ne_top hN
    calc ∫⁻ xs, C.schNrm (C.termK j xs ω) y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)
        ≤ ∫⁻ xs, K ^ (j + 1) * (C.schS j y (Real.sqrt 2)).indicator
            (fun xs => N ^ (j + 1) * C.schChain C.schP j xs (C.schNrm ω) y) xs
            ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
          exact lintegral_mono fun xs => (hKb j xs ω y).trans
            (mul_le_mul_right (Set.indicator_mono (fun xs => C.sch_nrm_chain j xs ω y) xs) _)
      _ = (K * N) ^ (j + 1) * C.schT C.schP j (C.schNrm ω) y := by
          rw [lintegral_const_mul' _ _ hKj, sch_lintegral_indicator_mul _ _ hNj, mul_pow,
            mul_assoc]
          rfl
  have hk : ∀ k ∈ Finset.range (Module.finrank ℝ V + 1),
      ‖(C.Kloc ω k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ ≤
        ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          ∫⁻ xs, C.schNrm (C.termK j xs ω) y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
    intro k hk
    refine (C.sch_enorm_frame_sum_le _ (fun j => ((-1 : ℝ) ^ j)) _ y (fun j => by simp)).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    refine (sch_enorm_clm_integral_le _ (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (𝕜 := ℝ) (ι := Fin k) (F := ℂ) ((C.frame y).symm : V →L[ℝ] V)) _).trans ?_
    exact lintegral_mono fun xs => C.sch_term_le_nrm _ (Finset.mem_range.1 hk) y
  calc C.schNrm (C.Kloc ω) y
      ≤ ∑ k ∈ Finset.range (Module.finrank ℝ V + 1), ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          ∫⁻ xs, C.schNrm (C.termK j xs ω) y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) :=
        Finset.sum_le_sum hk
    _ = N * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          ∫⁻ xs, C.schNrm (C.termK j xs ω) y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl
    _ ≤ N * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          (K * N) ^ (j + 1) * C.schT C.schP j (C.schNrm ω) y := by
        gcongr with j
        exact hterm j
    _ ≤ N * ((K * N + 1) ^ (Module.finrank ℝ V + 1) *
          ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), C.schT C.schP j (C.schNrm ω) y) := by
        gcongr
        exact sch_sum_pow_le _ _ _
    _ = _ := (mul_assoc _ _ _).symm

theorem sch_nrm_Eloc : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (ω : TForm V) (y : V),
    C.schNrm (C.Eloc ω) y ≤
      K * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), C.schT C.schQ j (C.schNrm ω) y := by
  obtain ⟨K, hK, hKb⟩ := C.sch_nrm_termE
  set N : ℝ≥0∞ := (Module.finrank ℝ V + 1 : ℝ≥0∞)
  have hN : N ≠ ∞ := by simp [N]
  refine ⟨N * (K + 1) ^ (Module.finrank ℝ V + 1),
    ENNReal.mul_ne_top hN (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨hK, ENNReal.one_ne_top⟩)),
    fun ω y => ?_⟩
  have hterm : ∀ j : ℕ, ∫⁻ xs, C.schNrm (C.termE j xs ω) y
      ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) ≤ K ^ (j + 1) * C.schT C.schQ j (C.schNrm ω) y := by
    intro j
    have hKj : K ^ (j + 1) ≠ ∞ := ENNReal.pow_ne_top hK
    calc ∫⁻ xs, C.schNrm (C.termE j xs ω) y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)
        ≤ ∫⁻ xs, K ^ (j + 1) * (C.schS j y (Real.sqrt 2)).indicator
            (fun xs => C.schChain C.schQ j xs (C.schNrm ω) y) xs
            ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) :=
          lintegral_mono fun xs => hKb j xs ω y
      _ = K ^ (j + 1) * C.schT C.schQ j (C.schNrm ω) y := by
          rw [lintegral_const_mul' _ _ hKj]
          rfl
  have hk : ∀ k ∈ Finset.range (Module.finrank ℝ V + 1),
      ‖(C.Eloc ω k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ ≤
        ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          ∫⁻ xs, C.schNrm (C.termE j xs ω) y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
    intro k hk
    have h1 := C.sch_enorm_frame_sum_le (Finset.range (Module.finrank ℝ V + 1)) (fun _ => (1 : ℝ))
      (fun j => ∫ xs, C.termE j xs ω k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) y
      (fun j => by simp)
    simp only [one_smul] at h1
    refine h1.trans (Finset.sum_le_sum fun j _ => ?_)
    refine (sch_enorm_clm_integral_le _ (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (𝕜 := ℝ) (ι := Fin k) (F := ℂ) ((C.frame y).symm : V →L[ℝ] V)) _).trans ?_
    exact lintegral_mono fun xs => C.sch_term_le_nrm _ (Finset.mem_range.1 hk) y
  calc C.schNrm (C.Eloc ω) y
      ≤ ∑ k ∈ Finset.range (Module.finrank ℝ V + 1), ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          ∫⁻ xs, C.schNrm (C.termE j xs ω) y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) :=
        Finset.sum_le_sum hk
    _ = N * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          ∫⁻ xs, C.schNrm (C.termE j xs ω) y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl
    _ ≤ N * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          K ^ (j + 1) * C.schT C.schQ j (C.schNrm ω) y := by
        gcongr with j
        exact hterm j
    _ ≤ N * ((K + 1) ^ (Module.finrank ℝ V + 1) *
          ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), C.schT C.schQ j (C.schNrm ω) y) := by
        gcongr
        exact sch_sum_pow_le _ _ _
    _ = _ := (mul_assoc _ _ _).symm

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_nrm_unfrm : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (f : V → Lam V) (z : V),
    C.schNrm (C.unfrm f) z ≤ K * ‖f z‖ₑ := by
  choose K hK0 hK using fun k => sch_toFib_symm_bound (V := V) k
  refine ⟨∑ k ∈ Finset.range (Module.finrank ℝ V + 1), ENNReal.ofReal (K k),
    ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top, fun f z => ?_⟩
  unfold schNrm
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k < Module.finrank ℝ V + 1 := Finset.mem_range.1 hk
  have he : (C.unfrm f k z).compContinuousLinearMap ((C.frame z).symm : V →L[ℝ] V) =
      (toFib V k).symm (WithLp.ofLp (f z) ⟨k, hk'⟩) := by
    simp only [unfrm, hk', dite_true]
    exact C.sch_compCLM_frame' _ z
  rw [he, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (hK0 k)]
  exact ENNReal.ofReal_le_ofReal ((hK k _).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (f z) ⟨k, hk'⟩) (hK0 k)))

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_enorm_frmT : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (ω : TForm V) (z : V),
    ‖C.frmT ω z‖ₑ ≤ K * C.schNrm ω z := by
  choose K hK0 hK using fun k => sch_toFib_bound (V := V) k
  refine ⟨∑ k ∈ Finset.range (Module.finrank ℝ V + 1), ENNReal.ofReal (K k),
    ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top, fun ω z => ?_⟩
  have h1 : ‖C.frmT ω z‖ ≤ ∑ k : Fin (Module.finrank ℝ V + 1), ‖C.frm (ω k) z‖ :=
    sch_norm_piLp_le_sum _
  have h2 : ‖C.frmT ω z‖ₑ ≤ ∑ k : Fin (Module.finrank ℝ V + 1), ‖C.frm (ω k) z‖ₑ := by
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => ofReal_norm _)
  refine h2.trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun k => ‖C.frm (ω k) z‖ₑ), schNrm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  calc ‖C.frm (ω k) z‖ₑ ≤ ENNReal.ofReal (K k) *
        ‖(ω k z).compContinuousLinearMap ((C.frame z).symm : V →L[ℝ] V)‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (hK0 k)]
        exact ENNReal.ofReal_le_ofReal (hK k _)
    _ ≤ _ := mul_le_mul_left
        (Finset.single_le_sum (f := fun k => ENNReal.ofReal (K k)) (fun _ _ => zero_le) hk) _

end Chart

end Bost.Lafforgue
