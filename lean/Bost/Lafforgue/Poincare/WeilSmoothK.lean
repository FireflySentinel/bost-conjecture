module

public import Bost.Lafforgue.Poincare.WeilSmoothAvg

@[expose] public section

open Set Filter Topology MeasureTheory Function

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem weilSmooth_zero_smul {k : ℕ} (a : Alt V k) : (0 : ℝ) • a = 0 := zero_smul ℝ a

omit [FiniteDimensional ℝ V] in
theorem weilSmooth_smul_zero {k : ℕ} (c : ℝ) : c • (0 : Alt V k) = 0 := by
  ext v
  simp

theorem weilSmooth_alt_eq_zero {k : ℕ} (hk : Module.finrank ℝ V < k) (a : Alt V k) : a = 0 := by
  ext v
  have h : ¬LinearIndependent ℝ v := by
    intro hv
    have := hv.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  exact a.toAlternatingMap.map_linearDependent v h

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem weilSmooth_hasCompactSupport_radius {E : Type} [NormedAddCommGroup E] {f : V → E}
    (hf : HasCompactSupport f) : ∃ r : ℝ, ∀ z, r < ‖z‖ → f z = 0 := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨r, fun z hz => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hr h
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

theorem weilSmooth_exists_radius {ω : TForm V} (hω : ω.IsTest) :
    ∃ R : ℝ, ∀ k z, R < ‖z‖ → ω k z = 0 := by
  have hfin : ∀ N : ℕ, ∃ R : ℝ, ∀ k ≤ N, ∀ z, R < ‖z‖ → ω k z = 0 := by
    intro N
    induction N with
    | zero =>
      obtain ⟨r, hr⟩ := weilSmooth_hasCompactSupport_radius (hω 0).2
      refine ⟨r, fun k hk z hz => ?_⟩
      have : k = 0 := by omega
      subst this
      exact hr z hz
    | succ N ih =>
      obtain ⟨R, hR⟩ := ih
      obtain ⟨r, hr⟩ := weilSmooth_hasCompactSupport_radius (hω (N + 1)).2
      refine ⟨max R r, fun k hk z hz => ?_⟩
      rcases Nat.lt_or_ge k (N + 1) with h | h
      · exact hR k (by omega) z (lt_of_le_of_lt (le_max_left _ _) hz)
      · have : k = N + 1 := by omega
        subst this
        exact hr z (lt_of_le_of_lt (le_max_right _ _) hz)
  obtain ⟨R, hR⟩ := hfin (Module.finrank ℝ V)
  refine ⟨R, fun k z hz => ?_⟩
  by_cases hk : k ≤ Module.finrank ℝ V
  · exact hR k hk z hz
  · exact weilSmooth_alt_eq_zero (by omega) _

theorem weilSmooth_constForm_zero : constForm (V := V) 0 = 0 := by
  funext k y
  cases k with
  | zero =>
    ext v
    simp [constForm]
  | succ k => rfl

namespace TForm

omit [FiniteDimensional ℝ V] in
theorem weilSmooth_wedge1_zero_left {k : ℕ} (b : Alt V k) : wedge1 (0 : V →L[ℝ] ℝ) b = 0 := by
  unfold wedge1
  rw [ContinuousLinearMap.zero_smulRight]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ)

omit [FiniteDimensional ℝ V] in
theorem weilSmooth_wedge1_zero_right (a : V →L[ℝ] ℝ) {k : ℕ} : wedge1 a (0 : Alt V k) = 0 := by
  unfold wedge1
  have h : a.smulRight (0 : Alt V k) = 0 := by
    ext v : 1
    exact smul_zero (A := Alt V k) (a v)
  rw [h]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ)

theorem weilSmooth_wedge_eq_zero_of_form (α : V → V →L[ℝ] ℝ) (Ω : TForm V) (y : V)
    (h : ∀ k, Ω k y = 0) (k : ℕ) : wedge α Ω k y = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    show wedge1 (α y) (Ω k y) = 0
    rw [h k]
    exact weilSmooth_wedge1_zero_right (α y)

theorem weilSmooth_wedge_eq_zero_of_one (α : V → V →L[ℝ] ℝ) (Ω : TForm V) (y : V)
    (h : α y = 0) (k : ℕ) : wedge α Ω k y = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    show wedge1 (α y) (Ω k y) = 0
    rw [h]
    exact weilSmooth_wedge1_zero_left (Ω k y)

theorem weilSmooth_wedgeList_eq_zero_of_form (m : ℕ) (αs : Fin m → V → V →L[ℝ] ℝ)
    (Ω : TForm V) (y : V) (h : ∀ k, Ω k y = 0) : ∀ k, wedgeList m αs Ω k y = 0 := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro k
    exact weilSmooth_wedge_eq_zero_of_form (αs 0) (wedgeList m (Fin.tail αs) Ω) y
      (ih (Fin.tail αs)) k

theorem weilSmooth_wedgeList_eq_zero_of_slot (m : ℕ) (αs : Fin m → V → V →L[ℝ] ℝ)
    (Ω : TForm V) (y : V) (i : Fin m) (h : αs i y = 0) : ∀ k, wedgeList m αs Ω k y = 0 := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    intro k
    show wedge (αs 0) (wedgeList m (Fin.tail αs) Ω) k y = 0
    cases i using Fin.cases with
    | zero => exact weilSmooth_wedge_eq_zero_of_one _ _ y h k
    | succ i =>
      exact weilSmooth_wedge_eq_zero_of_form _ _ y (ih (Fin.tail αs) i h) k

end TForm

variable [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem weilSmooth_dist_nonneg (a b : V) : 0 ≤ C.dist a b := by
  have h := C.dist_triangle a b a
  rw [C.dist_self, C.dist_comm b a] at h
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
theorem weilSmooth_norm_le (a b : V) : ‖a‖ ≤ ‖b‖ + C.dist b a := by
  have h := C.dist_triangle 0 b a
  rwa [C.dist_zero_left, C.dist_zero_left] at h

omit [MeasurableSpace V] [BorelSpace V] in
theorem weilSmooth_geod_one (u y : V) : C.geod u 1 y = y := by
  rw [C.geod_symm, sub_self]
  calc C.geod y 0 u = C.geod (C.sec y • (0 : V)) 0 (C.sec y • ((C.sec y)⁻¹ • u)) := by
        rw [C.sec_smul_zero, smul_inv_smul]
    _ = C.sec y • C.geod 0 0 ((C.sec y)⁻¹ • u) := (C.smul_geod _ _ _ _).symm
    _ = y := by rw [C.geod_zero_left, zero_smul, C.sec_smul_zero]

omit [MeasurableSpace V] [BorelSpace V] in
theorem weilSmooth_dist_geod_le (u y : V) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    C.dist (C.geod u t y) y ≤ C.dist u y := by
  have h := C.dist_geod u y t 1 ht ⟨zero_le_one, le_rfl⟩
  rw [C.weilSmooth_geod_one] at h
  rw [h]
  have h1 : |t - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  exact mul_le_of_le_one_left (C.weilSmooth_dist_nonneg u y) h1

omit [MeasurableSpace V] [BorelSpace V] in
theorem weilSmooth_far_of_notMem (y₀ y : V) (hy : y ∈ Metric.ball y₀ 1) {m : ℕ} (xs : Fin m → V)
    (hxs : xs ∉ Set.pi univ fun _ => Metric.closedBall (0 : V) (‖y₀‖ + 3)) :
    ∃ i, 2 < C.dist (xs i) y := by
  have hex : ∃ i, ‖y₀‖ + 3 < ‖xs i‖ := by
    by_contra hcon
    push Not at hcon
    exact hxs fun i _ => by rw [Metric.mem_closedBall, dist_zero_right]; exact hcon i
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h1 : ‖y‖ - ‖y₀‖ ≤ ‖y - y₀‖ := norm_sub_norm_le y y₀
  have h2 := C.weilSmooth_norm_le (xs i) y
  have h3 := C.dist_comm y (xs i)
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
theorem weilSmooth_radialAt_eq_zero (u : V) (η : TForm V) (k : ℕ) (y : V)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, η (k + 1) (C.geod u t y) = 0) : C.radialAt u η k y = 0 := by
  rw [radialAt_eq]
  have h0 : EqOn (C.radInt u η k y) (fun _ => 0) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [radInt]
    rw [h t ht]
    ext v
    simp
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

theorem weilSmooth_avgHom_eq_zero (x : V) (η : TForm V) (k : ℕ) (y : V)
    (h : ∀ u, C.dist x u < 2 → ∀ t ∈ Icc (0 : ℝ) 1, η (k + 1) (C.geod u t y) = 0) :
    C.avgHom x η k y = 0 := by
  show ∫ u, C.tauW x u • C.radialAt u η k y ∂C.vol = 0
  have h0 : (fun u => C.tauW x u • C.radialAt u η k y) = fun _ => 0 := by
    funext u
    by_cases hu : C.dist x u < 2
    · rw [C.weilSmooth_radialAt_eq_zero u η k y (h u hu)]
      exact weilSmooth_smul_zero _
    · have h2 := not_lt.1 hu
      rw [C.tauW_eq_zero' x u (by nlinarith)]
      exact weilSmooth_zero_smul _
  rw [h0, integral_zero]

theorem weilSmooth_epsAt_eq_zero (x : V) (η : TForm V)
    (h : ∀ u, C.dist x u < 2 → η 0 u = 0) : C.epsAt x η = 0 := by
  show ∫ u, C.tauW x u • evalZero (η 0 u) ∂C.vol = 0
  have h0 : (fun u => C.tauW x u • evalZero (η 0 u)) = fun _ => 0 := by
    funext u
    by_cases hu : C.dist x u < 2
    · rw [h u hu]
      show C.tauW x u • (0 : ℂ) = 0
      exact smul_zero _
    · have h2 := not_lt.1 hu
      rw [C.tauW_eq_zero' x u (by nlinarith), zero_smul]
  rw [h0, integral_zero]

theorem weilSmooth_chain'_vanish (m : ℕ) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    ∀ (R : ℝ) (η : TForm V), (∀ k z, R < ‖z‖ → η k z = 0) →
    ∀ (d : ℝ) (xs : Fin m → V) (z : V), 0 ≤ d → (∀ i, C.dist (xs i) z ≤ d) →
      R + a + b * d < ‖z‖ → ∀ k, C.chain' m xs η k z = 0 := by
  induction m with
  | zero =>
    refine ⟨0, 0, le_rfl, le_rfl, fun R η hη d xs z _ _ hz k => ?_⟩
    exact hη k z (by linarith)
  | succ m ih =>
    obtain ⟨a, b, ha, hb, H⟩ := ih
    refine ⟨a + 2 * b + 2, 2 * b + 1, by linarith, by linarith,
      fun R η hη d xs z hd hxs hz k => ?_⟩
    show C.avgHom (xs (Fin.last m)) (C.chain' m (Fin.init xs) η) k z = 0
    apply C.weilSmooth_avgHom_eq_zero
    intro u hu t ht
    have hg := C.weilSmooth_dist_geod_le u z t ht
    have h1 := C.dist_triangle u (xs (Fin.last m)) z
    have h1' : C.dist u (xs (Fin.last m)) = C.dist (xs (Fin.last m)) u := C.dist_comm _ _
    have hlast := hxs (Fin.last m)
    have hw : C.dist (C.geod u t z) z ≤ 2 + d := by linarith
    refine H R η hη (2 * d + 2) (Fin.init xs) (C.geod u t z) (by linarith) (fun i => ?_) ?_ (k + 1)
    · have h2 := C.dist_triangle (xs (Fin.castSucc i)) z (C.geod u t z)
      have h2' : C.dist z (C.geod u t z) = C.dist (C.geod u t z) z := C.dist_comm _ _
      have h3 := hxs (Fin.castSucc i)
      show C.dist (xs (Fin.castSucc i)) (C.geod u t z) ≤ 2 * d + 2
      linarith
    · have h4 := C.weilSmooth_norm_le z (C.geod u t z)
      nlinarith

theorem weilSmooth_termK_apply (j : ℕ) (xs : Fin (j + 1) → V) (ω : TForm V) (k : ℕ) (y : V) :
    C.termK j xs ω k y = C.tauW (xs 0) y •
      TForm.wedgeList j (fun i => C.dtau (xs i.succ)) (C.chain' (j + 1) xs ω) k y := by
  show C.tauW (xs 0) y • C.wedges j xs (C.chain j xs ω) k y = _
  rw [C.wedges_eq, C.chain_eq]

theorem weilSmooth_termE_apply_zero (xs : Fin (0 + 1) → V) (ω : TForm V) (k : ℕ) (y : V) :
    C.termE 0 xs ω k y = C.tauW (xs 0) y • constForm (C.epsAt (xs 0) ω) k y := rfl

theorem weilSmooth_termE_apply_succ (j : ℕ) (xs : Fin (j + 1 + 1) → V) (ω : TForm V) (k : ℕ)
    (y : V) :
    C.termE (j + 1) xs ω k y = C.tauW (xs 0) y •
      TForm.wedgeList (j + 1) (fun i => C.dtau (xs i.succ))
        (constForm (C.epsAt (xs (Fin.last (j + 1))) (C.chain' (j + 1) (Fin.init xs) ω))) k y := by
  show C.tauW (xs 0) y • C.wedges (j + 1) xs
    (constForm (C.epsAt (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) ω))) k y = _
  rw [C.wedges_eq, C.chain_eq]

theorem weilSmooth_termK_eq_zero_of_far (j : ℕ) (xs : Fin (j + 1) → V) (ω : TForm V) (y : V)
    (i : Fin (j + 1)) (hi : 2 < C.dist (xs i) y) (k : ℕ) : C.termK j xs ω k y = 0 := by
  rw [C.weilSmooth_termK_apply]
  cases i using Fin.cases with
  | zero =>
    rw [C.tauW_eq_zero' (xs 0) y (by nlinarith)]
    exact weilSmooth_zero_smul _
  | succ i =>
    rw [TForm.weilSmooth_wedgeList_eq_zero_of_slot j (fun i => C.dtau (xs i.succ)) _ y i
      (C.dtau_eq_zero (xs i.succ) y (by nlinarith)) k]
    exact weilSmooth_smul_zero _

theorem weilSmooth_termE_eq_zero_of_far (j : ℕ) (xs : Fin (j + 1) → V) (ω : TForm V) (y : V)
    (i : Fin (j + 1)) (hi : 2 < C.dist (xs i) y) (k : ℕ) : C.termE j xs ω k y = 0 := by
  cases j with
  | zero =>
    rw [C.weilSmooth_termE_apply_zero]
    have : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
    subst this
    rw [C.tauW_eq_zero' (xs 0) y (by nlinarith)]
    exact weilSmooth_zero_smul _
  | succ j =>
    rw [C.weilSmooth_termE_apply_succ]
    cases i using Fin.cases with
    | zero =>
      rw [C.tauW_eq_zero' (xs 0) y (by nlinarith)]
      exact weilSmooth_zero_smul _
    | succ i =>
      rw [TForm.weilSmooth_wedgeList_eq_zero_of_slot (j + 1) (fun i => C.dtau (xs i.succ)) _ y i
        (C.dtau_eq_zero (xs i.succ) y (by nlinarith)) k]
      exact weilSmooth_smul_zero _

theorem weilSmooth_termK_radius {ω : TForm V} (hω : ω.IsTest) (j : ℕ) :
    ∃ R : ℝ, ∀ xs k y, R < ‖y‖ → C.termK j xs ω k y = 0 := by
  obtain ⟨R0, hR0⟩ := weilSmooth_exists_radius hω
  obtain ⟨a, b, -, -, H⟩ := C.weilSmooth_chain'_vanish (j + 1)
  refine ⟨R0 + a + b * 2, fun xs k y hy => ?_⟩
  by_cases hall : ∀ i, C.dist (xs i) y ≤ 2
  · rw [C.weilSmooth_termK_apply, TForm.weilSmooth_wedgeList_eq_zero_of_form j _ _ y
      (H R0 ω hR0 2 xs y (by norm_num) hall hy) k]
    exact weilSmooth_smul_zero _
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact C.weilSmooth_termK_eq_zero_of_far j xs ω y i hi k

theorem weilSmooth_termE_radius {ω : TForm V} (hω : ω.IsTest) (j : ℕ) :
    ∃ R : ℝ, ∀ xs k y, R < ‖y‖ → C.termE j xs ω k y = 0 := by
  obtain ⟨R0, hR0⟩ := weilSmooth_exists_radius hω
  cases j with
  | zero =>
    refine ⟨R0 + 4, fun xs k y hy => ?_⟩
    by_cases h0 : C.dist (xs 0) y ≤ 2
    · have he : C.epsAt (xs 0) ω = 0 := by
        apply C.weilSmooth_epsAt_eq_zero
        intro u hu
        apply hR0 0 u
        have h1 := C.weilSmooth_norm_le y u
        have h2 := C.dist_triangle u (xs 0) y
        have h3 := C.dist_comm u (xs 0)
        linarith
      rw [C.weilSmooth_termE_apply_zero, he, weilSmooth_constForm_zero]
      exact weilSmooth_smul_zero _
    · exact C.weilSmooth_termE_eq_zero_of_far 0 xs ω y 0 (by linarith [not_le.1 h0]) k
  | succ j =>
    obtain ⟨a, b, -, -, H⟩ := C.weilSmooth_chain'_vanish (j + 1)
    refine ⟨R0 + a + b * 6 + 4, fun xs k y hy => ?_⟩
    by_cases hall : ∀ i, C.dist (xs i) y ≤ 2
    · have he : C.epsAt (xs (Fin.last (j + 1))) (C.chain' (j + 1) (Fin.init xs) ω) = 0 := by
        apply C.weilSmooth_epsAt_eq_zero
        intro u hu
        have hl := hall (Fin.last (j + 1))
        have hlc := C.dist_comm y (xs (Fin.last (j + 1)))
        refine H R0 ω hR0 6 (Fin.init xs) u (by norm_num) (fun i => ?_) ?_ 0
        · have h1 := C.dist_triangle (xs (Fin.castSucc i)) y u
          have h2 := C.dist_triangle y (xs (Fin.last (j + 1))) u
          have h3 := hall (Fin.castSucc i)
          show C.dist (xs (Fin.castSucc i)) u ≤ 6
          linarith
        · have h1 := C.weilSmooth_norm_le y u
          have h2 := C.dist_triangle u (xs (Fin.last (j + 1))) y
          have h3 := C.dist_comm u (xs (Fin.last (j + 1)))
          linarith
      rw [C.weilSmooth_termE_apply_succ, he, weilSmooth_constForm_zero,
        TForm.weilSmooth_wedgeList_eq_zero_of_form (j + 1) _ _ y (fun k => rfl) k]
      exact weilSmooth_smul_zero _
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact C.weilSmooth_termE_eq_zero_of_far _ xs ω y i hi k

theorem weilSmooth_jsmooth_termK (j : ℕ) {ω : TForm V} (hω : ω.Smooth) :
    TForm.JSmooth (fun xs : Fin (j + 1) → V => C.termK j xs ω) := by
  have e : (fun xs : Fin (j + 1) → V => C.termK j xs ω) = fun xs => TForm.smulFun (C.tauW (xs 0))
      (TForm.wedgeList j (fun i => C.dtau (xs i.succ)) (C.chain' (j + 1) xs ω)) := by
    funext xs
    show TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (C.chain j xs ω)) = _
    rw [C.wedges_eq, C.chain_eq]
  rw [e]
  refine TForm.JSmooth.smulFun (f := fun xs : Fin (j + 1) → V => C.tauW (xs 0)) ?_
    (TForm.JSmooth.wedgeList j (αs := fun (xs : Fin (j + 1) → V) i => C.dtau (xs i.succ))
      (fun i => ?_) (C.jsmooth_chain'' (j + 1) hω))
  · exact weilSmooth_cd_comp C.contDiff_tauW'
      (((contDiff_pi.1 contDiff_id 0).comp contDiff_fst).prodMk contDiff_snd) fun _ => rfl
  · exact weilSmooth_cd_comp C.contDiff_dtau
      (((contDiff_pi.1 contDiff_id i.succ).comp contDiff_fst).prodMk contDiff_snd) fun _ => rfl

theorem weilSmooth_jsmooth_termE (j : ℕ) {ω : TForm V} (hω : ω.Smooth) :
    TForm.JSmooth (fun xs : Fin (j + 1) → V => C.termE j xs ω) := by
  cases j with
  | zero =>
    have hc : ContDiff ℝ (⊤ : ℕ∞) fun xs : Fin (0 + 1) → V => C.epsAt (xs 0) ω :=
      weilSmooth_cd_comp (C.contDiff_epsAt' (P := ℝ) (Ω := fun _ => ω) (TForm.jsmooth_const hω))
        ((contDiff_const (c := (0 : ℝ))).prodMk (contDiff_pi.1 contDiff_id 0)) fun _ => rfl
    refine TForm.JSmooth.smulFun (f := fun xs : Fin (0 + 1) → V => C.tauW (xs 0)) ?_
      (TForm.jsmooth_constForm hc)
    exact weilSmooth_cd_comp C.contDiff_tauW'
      (((contDiff_pi.1 contDiff_id 0).comp contDiff_fst).prodMk contDiff_snd) fun _ => rfl
  | succ j =>
    have e : (fun xs : Fin (j + 1 + 1) → V => C.termE (j + 1) xs ω) = fun xs =>
        TForm.smulFun (C.tauW (xs 0)) (TForm.wedgeList (j + 1) (fun i => C.dtau (xs i.succ))
          (constForm (C.epsAt (xs (Fin.last (j + 1))) (C.chain' (j + 1) (Fin.init xs) ω)))) := by
      funext xs
      show TForm.smulFun (C.tauW (xs 0)) (C.wedges (j + 1) xs
        (constForm (C.epsAt (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) ω)))) = _
      rw [C.wedges_eq, C.chain_eq]
    rw [e]
    have hc : ContDiff ℝ (⊤ : ℕ∞) fun xs : Fin (j + 1 + 1) → V =>
        C.epsAt (xs (Fin.last (j + 1))) (C.chain' (j + 1) (Fin.init xs) ω) :=
      weilSmooth_cd_comp (C.contDiff_epsAt' (C.jsmooth_chain'' (j + 1) hω))
        ((contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id (Fin.castSucc i)).prodMk
          (contDiff_pi.1 contDiff_id (Fin.last (j + 1)))) fun _ => rfl
    refine TForm.JSmooth.smulFun (f := fun xs : Fin (j + 1 + 1) → V => C.tauW (xs 0)) ?_
      (TForm.JSmooth.wedgeList (j + 1)
        (αs := fun (xs : Fin (j + 1 + 1) → V) i => C.dtau (xs i.succ))
        (fun i => ?_) (TForm.jsmooth_constForm hc))
    · exact weilSmooth_cd_comp C.contDiff_tauW'
        (((contDiff_pi.1 contDiff_id 0).comp contDiff_fst).prodMk contDiff_snd) fun _ => rfl
    · exact weilSmooth_cd_comp C.contDiff_dtau
        (((contDiff_pi.1 contDiff_id i.succ).comp contDiff_fst).prodMk contDiff_snd) fun _ => rfl

theorem weilSmooth_contDiff_integral (j : ℕ) {G : (Fin (j + 1) → V) → TForm V}
    (hG : TForm.JSmooth G) (hloc : ∀ xs y k, (∃ i, 2 < C.dist (xs i) y) → G xs k y = 0)
    (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) fun y => ∫ xs, G xs k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
  refine contDiff_integral_param (F := fun y xs => G xs k y)
    (weilSmooth_cd_comp (hG k) (contDiff_snd.prodMk contDiff_fst) fun _ => rfl) ?_
  intro y₀
  exact ⟨Metric.ball y₀ 1, Metric.ball_mem_nhds _ one_pos,
    Set.pi univ fun _ => Metric.closedBall (0 : V) (‖y₀‖ + 3),
    isCompact_univ_pi fun _ => isCompact_closedBall _ _,
    fun y hy xs hxs => hloc xs y k (C.weilSmooth_far_of_notMem y₀ y hy xs hxs)⟩

theorem weilSmooth_hasFDerivAt_integral (j : ℕ) {G : (Fin (j + 1) → V) → TForm V}
    (hG : TForm.JSmooth G) (hloc : ∀ xs y k, (∃ i, 2 < C.dist (xs i) y) → G xs k y = 0)
    (k : ℕ) (y₀ : V) :
    HasFDerivAt (fun y => ∫ xs, G xs k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol))
      (∫ xs, fderiv ℝ (fun y => G xs k y) y₀ ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) y₀ :=
  hasFDerivAt_integral_param (F := fun y xs => G xs k y)
    (weilSmooth_cd_comp (hG k) (contDiff_snd.prodMk contDiff_fst) fun _ => rfl)
    (WithTop.coe_le_coe.2 le_top) (Metric.ball_mem_nhds y₀ one_pos)
    (isCompact_univ_pi fun _ => isCompact_closedBall (0 : V) (‖y₀‖ + 3))
    fun y hy xs hxs => hloc xs y k (C.weilSmooth_far_of_notMem y₀ y hy xs hxs)

theorem weilSmooth_sum_radius (N : ℕ) (Rf : ℕ → ℝ) :
    ∀ j ∈ Finset.range N, Rf j ≤ ∑ i ∈ Finset.range N, |Rf i| := by
  intro j hj
  have h1 : |Rf j| ≤ ∑ i ∈ Finset.range N, |Rf i| :=
    Finset.single_le_sum (f := fun i => |Rf i|) (fun i _ => abs_nonneg _) hj
  linarith [le_abs_self (Rf j)]

theorem weilSmooth_isTest_Kloc {ω : TForm V} (hω : ω.IsTest) : (C.Kloc ω).IsTest := by
  have hs : ω.Smooth := fun k => (hω k).1
  intro k
  constructor
  · show ContDiff ℝ _ fun y => ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), ((-1 : ℝ) ^ j) •
      ∫ xs, C.termK j xs ω k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)
    refine ContDiff.sum fun j _ => ContDiff.const_smul _ ?_
    exact C.weilSmooth_contDiff_integral j (C.weilSmooth_jsmooth_termK j hs)
      (fun xs y k ⟨i, hi⟩ => C.weilSmooth_termK_eq_zero_of_far j xs ω y i hi k) k
  · choose Rf hRf using fun j => C.weilSmooth_termK_radius hω j
    refine HasCompactSupport.intro
      (isCompact_closedBall (0 : V) (∑ i ∈ Finset.range (Module.finrank ℝ V + 1), |Rf i|))
      fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    refine Finset.sum_eq_zero fun j hj => ?_
    have h0 : (fun xs => C.termK j xs ω k y) = fun _ => 0 := funext fun xs =>
      hRf j xs k y (lt_of_le_of_lt (weilSmooth_sum_radius _ Rf j hj) hy)
    rw [h0, integral_zero]
    exact weilSmooth_smul_zero _

theorem weilSmooth_isTest_Eloc {ω : TForm V} (hω : ω.IsTest) : (C.Eloc ω).IsTest := by
  have hs : ω.Smooth := fun k => (hω k).1
  intro k
  constructor
  · show ContDiff ℝ _ fun y => ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
      ∫ xs, C.termE j xs ω k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)
    refine ContDiff.sum fun j _ => ?_
    exact C.weilSmooth_contDiff_integral j (C.weilSmooth_jsmooth_termE j hs)
      (fun xs y k ⟨i, hi⟩ => C.weilSmooth_termE_eq_zero_of_far j xs ω y i hi k) k
  · choose Rf hRf using fun j => C.weilSmooth_termE_radius hω j
    refine HasCompactSupport.intro
      (isCompact_closedBall (0 : V) (∑ i ∈ Finset.range (Module.finrank ℝ V + 1), |Rf i|))
      fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    refine Finset.sum_eq_zero fun j hj => ?_
    have h0 : (fun xs => C.termE j xs ω k y) = fun _ => 0 := funext fun xs =>
      hRf j xs k y (lt_of_le_of_lt (weilSmooth_sum_radius _ Rf j hj) hy)
    rw [h0, integral_zero]

theorem weilSmooth_d_Kloc {ω : TForm V} (hω : ω.IsTest) :
    (C.Kloc ω).d = fun k y => ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
      ((-1 : ℝ) ^ j) • ∫ xs, (C.termK j xs ω).d k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
  have hs : ω.Smooth := fun k => (hω k).1
  have hloc : ∀ j, ∀ xs y k, (∃ i, 2 < C.dist (xs i) y) → C.termK j xs ω k y = 0 :=
    fun j xs y k ⟨i, hi⟩ => C.weilSmooth_termK_eq_zero_of_far j xs ω y i hi k
  funext k y
  cases k with
  | zero =>
    show (0 : Alt V 0) = _
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : (fun xs => (C.termK j xs ω).d 0 y) = fun _ => (0 : Alt V 0) := rfl
    rw [h0, integral_zero]
    exact weilSmooth_smul_zero _
  | succ k =>
    have hfun : C.Kloc ω k = ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), ((-1 : ℝ) ^ j) •
        fun y => ∫ xs, C.termK j xs ω k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
      funext y'
      rw [Finset.sum_apply]
      rfl
    have hK : HasFDerivAt (C.Kloc ω k)
        (∑ j ∈ Finset.range (Module.finrank ℝ V + 1), ((-1 : ℝ) ^ j) •
          ∫ xs, fderiv ℝ (fun y => C.termK j xs ω k y) y
            ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) y := by
      rw [hfun]
      exact HasFDerivAt.sum fun j _ =>
        (C.weilSmooth_hasFDerivAt_integral j (C.weilSmooth_jsmooth_termK j hs) (hloc j) k y
          ).const_smul ((-1 : ℝ) ^ j)
    show ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (C.Kloc ω k) y) = _
    rw [hK.fderiv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.map_smul, ← ContinuousLinearMap.integral_comp_comm _
      (integrable_fderiv_param (F := fun y xs => C.termK j xs ω k y)
        (weilSmooth_cd_comp (C.weilSmooth_jsmooth_termK j hs k) (contDiff_snd.prodMk contDiff_fst)
          fun _ => rfl)
        (WithTop.coe_le_coe.2 le_top) (Metric.ball_mem_nhds y one_pos)
        (isCompact_univ_pi fun _ => isCompact_closedBall (0 : V) (‖y‖ + 3))
        fun y' hy xs hxs => hloc j xs y' k (C.weilSmooth_far_of_notMem y y' hy xs hxs))]
    rfl

end Chart

end Bost.Lafforgue
