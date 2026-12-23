module

public import Bost.Amenable.Reiter
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section
open scoped Pointwise NNReal ENNReal InnerProductSpace
open Filter Set MeasureTheory MeasureTheory.Measure Topology Bost.Analytic DomMulAct

namespace Bost.Amenable

instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

section Sum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem memℓp_two {f : ℕ → E} (h : Summable fun n => ‖f n‖ ^ 2) : Memℓp f 2 :=
  memℓp_gen (by simpa [Real.rpow_two] using h)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem lp_norm_sq (f : lp (fun _ : ℕ => E) 2) : ‖f‖ ^ 2 = ∑' n, ‖f n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simpa [Real.rpow_two] using h

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem lp_sum_le_norm_sq (f : lp (fun _ : ℕ => E) 2) (s : Finset ℕ) :
    ∑ n ∈ s, ‖f n‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) f s
  simpa [Real.rpow_two] using h

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem summable_lp_sq (f : lp (fun _ : ℕ => E) 2) : Summable fun n => ‖f n‖ ^ 2 := by
  have h := (lp.memℓp f).summable (p := 2) (by norm_num)
  simpa [Real.rpow_two] using h

def diagMap (T : E ≃ₗᵢ[ℝ] E) : lp (fun _ : ℕ => E) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ => E) 2 where
  toFun v := ⟨fun n => T (v n), memℓp_two (by simpa using summable_lp_sq v)⟩
  invFun v := ⟨fun n => T.symm (v n), memℓp_two (by simpa using summable_lp_sq v)⟩
  map_add' v w := by ext n; exact map_add T (v n) (w n)
  map_smul' c v := by ext n; exact map_smul T c (v n)
  left_inv v := by ext n; simp
  right_inv v := by ext n; simp
  norm_map' v := by
    have h1 := lp_norm_sq (E := E) ⟨fun n => T (v n), memℓp_two (by simpa using summable_lp_sq v)⟩
    have h2 := lp_norm_sq v
    simp only [LinearIsometryEquiv.norm_map] at h1
    change ‖(⟨fun n => T (v n), _⟩ : lp (fun _ : ℕ => E) 2)‖ = ‖v‖
    have h3 : ‖(⟨fun n => T (v n), memℓp_two (by simpa using summable_lp_sq v)⟩ :
        lp (fun _ : ℕ => E) 2)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [h1, h2]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

omit [CompleteSpace E] in
theorem diagMap_apply (T : E ≃ₗᵢ[ℝ] E) (v : lp (fun _ : ℕ => E) 2) (n : ℕ) :
    diagMap T v n = T (v n) := rfl

variable {G : Type*} [Group G] [TopologicalSpace G]

def diagHom (ρ : G →* (E ≃ₗᵢ[ℝ] E)) : G →* (lp (fun _ : ℕ => E) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ => E) 2)
    where
  toFun g := diagMap (ρ g)
  map_one' := by ext v n; simp [diagMap_apply]
  map_mul' g h := by ext v n; simp [diagMap_apply]

theorem sq_le_geom {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (M n : ℕ) (h2 : x ≤ 2 * c)
    (hn : M ≤ n → x ≤ c * (1 / 2) ^ n) : x ^ 2 ≤ (4 * c ^ 2 * 4 ^ M) * (1 / 4) ^ n := by
  have h4 : (1 / 4 : ℝ) ^ n = ((1 / 2) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  by_cases h : M ≤ n
  · have hx2 : x ^ 2 ≤ (c * (1 / 2) ^ n) ^ 2 := pow_le_pow_left₀ hx (hn h) 2
    calc x ^ 2 ≤ (c * (1 / 2) ^ n) ^ 2 := hx2
      _ = c ^ 2 * (1 / 4) ^ n := by rw [h4]; ring
      _ ≤ (4 * c ^ 2 * 4 ^ M) * (1 / 4) ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (1 : ℝ) ≤ 4 * 4 ^ M := by
            have : (1 : ℝ) ≤ 4 ^ M := one_le_pow₀ (by norm_num)
            linarith
          nlinarith [sq_nonneg c]
  · push Not at h
    have hx2 : x ^ 2 ≤ 4 * c ^ 2 := by nlinarith
    have hM : (4 : ℝ) ^ M * (1 / 4) ^ n ≥ 1 := by
      rw [← Nat.sub_add_cancel h.le, pow_add, mul_assoc, ← mul_pow]
      norm_num
      exact one_le_pow₀ (by norm_num)
    nlinarith [sq_nonneg c]

theorem summable_geom_bound (C : ℝ) : Summable fun n : ℕ => C * (1 / 4 : ℝ) ^ n :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C

variable [IsTopologicalGroup G]

omit [IsTopologicalGroup G] [CompleteSpace E] in
theorem haagerup_of_vectors (K : CompactExhaustion G) (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (hρ : ∀ v, Continuous fun g => ρ g v) (ξ : ℕ → E) (hξ1 : ∀ n, ‖ξ n‖ = 1)
    (hξK : ∀ n, ∀ g ∈ K n, ‖ρ g (ξ n) - ξ n‖ ≤ (1 / 2) ^ n)
    (hξS : ∀ n, ∃ S : Set G, IsCompact S ∧ ∀ g ∉ S, 1 ≤ ‖ρ g (ξ n) - ξ n‖) :
    ∃ (π : G →* (lp (fun _ : ℕ => E) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ => E) 2))
      (b : G → lp (fun _ : ℕ => E) 2),
      (∀ g h, b (g * h) = π g (b h) + b g) ∧ Continuous b ∧ (∀ v, Continuous fun g => π g v) ∧
        Tendsto (fun g => ‖b g‖) (cocompact G) atTop := by
  have hle2 : ∀ n g, ‖ρ g (ξ n) - ξ n‖ ≤ 2 := fun n g => by
    calc ‖ρ g (ξ n) - ξ n‖ ≤ ‖ρ g (ξ n)‖ + ‖ξ n‖ := norm_sub_le _ _
      _ = 2 := by rw [LinearIsometryEquiv.norm_map, hξ1]; norm_num
  have hbound : ∀ g, ∃ M : ℕ, ∀ n, ‖ρ g (ξ n) - ξ n‖ ^ 2 ≤ (4 * 1 ^ 2 * 4 ^ M) * (1 / 4) ^ n :=
    fun g => by
      obtain ⟨M, hM⟩ := K.exists_mem g
      exact ⟨M, fun n => sq_le_geom zero_le_one (norm_nonneg _) M n (by simpa using hle2 n g)
        fun h => by simpa using hξK n g (K.subset h hM)⟩
  let b : G → lp (fun _ : ℕ => E) 2 := fun g =>
    ⟨fun n => ρ g (ξ n) - ξ n, memℓp_two (by
      obtain ⟨M, hM⟩ := hbound g
      exact Summable.of_nonneg_of_le (fun n => by positivity) hM (summable_geom_bound _))⟩
  have hb : ∀ g n, b g n = ρ g (ξ n) - ξ n := fun _ _ => rfl
  refine ⟨diagHom ρ, b, fun g h => ?_, ?_, fun v => ?_, ?_⟩
  · ext n
    simp only [lp.coeFn_add, Pi.add_apply, hb, diagHom, MonoidHom.coe_mk, OneHom.coe_mk,
      diagMap_apply, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_sub]
    abel
  · refine continuous_iff_continuousAt.2 fun g₀ => ?_
    obtain ⟨M, hM⟩ := K.exists_mem g₀
    have hnhds : K (M + 1) ∈ 𝓝 g₀ := mem_interior_iff_mem_nhds.1 (K.subset_interior_succ M hM)
    have hsq : Tendsto (fun g => ‖b g - b g₀‖ ^ 2) (𝓝 g₀) (𝓝 0) := by
      have hT := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 g₀)
        (f := fun g n => ‖ρ g (ξ n) - ρ g₀ (ξ n)‖ ^ 2) (g := fun _ => (0 : ℝ))
        (summable_geom_bound (4 * 2 ^ 2 * 4 ^ (M + 1)))
        (fun n => by
          have hc : Tendsto (fun g => ρ g (ξ n) - ρ g₀ (ξ n)) (𝓝 g₀) (𝓝 0) := by
            have := ((hρ (ξ n)).tendsto g₀).sub_const (ρ g₀ (ξ n))
            simpa using this
          simpa using (hc.norm.pow 2))
        (Filter.mem_of_superset hnhds fun g hg n => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          refine sq_le_geom zero_le_two (norm_nonneg _) (M + 1) n ?_ fun h => ?_
          · calc ‖ρ g (ξ n) - ρ g₀ (ξ n)‖ = ‖(ρ g (ξ n) - ξ n) - (ρ g₀ (ξ n) - ξ n)‖ := by
                  congr 1; abel
              _ ≤ ‖ρ g (ξ n) - ξ n‖ + ‖ρ g₀ (ξ n) - ξ n‖ := norm_sub_le _ _
              _ ≤ 2 * 2 := by linarith [hle2 n g, hle2 n g₀]
          · calc ‖ρ g (ξ n) - ρ g₀ (ξ n)‖ = ‖(ρ g (ξ n) - ξ n) - (ρ g₀ (ξ n) - ξ n)‖ := by
                  congr 1; abel
              _ ≤ ‖ρ g (ξ n) - ξ n‖ + ‖ρ g₀ (ξ n) - ξ n‖ := norm_sub_le _ _
              _ ≤ 2 * (1 / 2) ^ n := by
                  linarith [hξK n g (K.subset h hg),
                    hξK n g₀ (K.subset (h.trans' (Nat.le_succ M)) hM)])
      simp only [tsum_zero] at hT
      refine hT.congr fun g => ?_
      rw [lp_norm_sq]
      refine tsum_congr fun n => ?_
      rw [lp.coeFn_sub, Pi.sub_apply, hb, hb, sub_sub_sub_cancel_right]
    have hn : Tendsto (fun g => ‖b g - b g₀‖) (𝓝 g₀) (𝓝 0) := by
      have := hsq.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    exact tendsto_iff_norm_sub_tendsto_zero.2 hn
  · refine continuous_iff_continuousAt.2 fun g₀ => ?_
    have hsq : Tendsto (fun g => ‖diagHom ρ g v - diagHom ρ g₀ v‖ ^ 2) (𝓝 g₀) (𝓝 0) := by
      have hT := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 g₀)
        (f := fun g n => ‖ρ g (v n) - ρ g₀ (v n)‖ ^ 2) (g := fun _ => (0 : ℝ))
        ((summable_lp_sq v).mul_left 4)
        (fun n => by
          have hc : Tendsto (fun g => ρ g (v n) - ρ g₀ (v n)) (𝓝 g₀) (𝓝 0) := by
            have := ((hρ (v n)).tendsto g₀).sub_const (ρ g₀ (v n))
            simpa using this
          simpa using (hc.norm.pow 2))
        (Eventually.of_forall fun g n => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h1 : ‖ρ g (v n) - ρ g₀ (v n)‖ ≤ 2 * ‖v n‖ := by
            calc ‖ρ g (v n) - ρ g₀ (v n)‖ ≤ ‖ρ g (v n)‖ + ‖ρ g₀ (v n)‖ := norm_sub_le _ _
              _ = 2 * ‖v n‖ := by simp only [LinearIsometryEquiv.norm_map]; ring
          nlinarith [norm_nonneg (ρ g (v n) - ρ g₀ (v n)), norm_nonneg (v n)])
      simp only [tsum_zero] at hT
      refine hT.congr fun g => ?_
      rw [lp_norm_sq]
      refine tsum_congr fun n => ?_
      rw [lp.coeFn_sub, Pi.sub_apply]
      rfl
    have hn : Tendsto (fun g => ‖diagHom ρ g v - diagHom ρ g₀ v‖) (𝓝 g₀) (𝓝 0) := by
      have := hsq.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    exact tendsto_iff_norm_sub_tendsto_zero.2 hn
  · choose S hSc hS using hξS
    refine tendsto_atTop.2 fun R => ?_
    rw [Filter.Eventually, mem_cocompact]
    refine ⟨⋃ n ∈ Finset.range ⌈R ^ 2⌉₊, S n,
      (Finset.range _).isCompact_biUnion fun n _ => hSc n, fun g hg => ?_⟩
    simp only [mem_compl_iff, mem_iUnion, Finset.mem_range, not_exists] at hg
    have h1 : (⌈R ^ 2⌉₊ : ℝ) ≤ ∑ n ∈ Finset.range ⌈R ^ 2⌉₊, ‖b g n‖ ^ 2 := by
      have : ∑ n ∈ Finset.range ⌈R ^ 2⌉₊, (1 : ℝ) ≤ ∑ n ∈ Finset.range ⌈R ^ 2⌉₊, ‖b g n‖ ^ 2 :=
        Finset.sum_le_sum fun n hn => by
          have := hS n g (hg n (Finset.mem_range.1 hn))
          rw [hb]
          nlinarith
      simpa using this
    have h2 := lp_sum_le_norm_sq (b g) (Finset.range ⌈R ^ 2⌉₊)
    have h3 : R ^ 2 ≤ ‖b g‖ ^ 2 := (Nat.le_ceil _).trans (h1.trans h2)
    show R ≤ ‖b g‖
    calc R ≤ |R| := le_abs_self R
      _ = Real.sqrt (R ^ 2) := (Real.sqrt_sq_eq_abs R).symm
      _ ≤ Real.sqrt (‖b g‖ ^ 2) := Real.sqrt_le_sqrt h3
      _ = ‖b g‖ := Real.sqrt_sq (norm_nonneg _)

end Sum

section L2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable (μ : Measure G) [IsHaarMeasure μ]

def rho2 : G →* (Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ) where
  toFun g :=
    { toFun := fun f => mk g⁻¹ • f
      invFun := fun f => mk g • f
      map_add' := fun f f' => smul_add _ f f'
      map_smul' := fun c f => smul_comm _ c f
      left_inv := fun f => by
        simp only
        rw [smul_smul, ← mk_mul, inv_mul_cancel, mk_one, one_smul]
      right_inv := fun f => by
        simp only
        rw [smul_smul, ← mk_mul, mul_inv_cancel, mk_one, one_smul]
      norm_map' := fun f => DomMulAct.norm_smul_Lp _ f }
  map_one' := by
    refine LinearIsometryEquiv.ext fun f => ?_
    show mk (1 : G)⁻¹ • f = f
    rw [inv_one, mk_one, one_smul]
  map_mul' g h := by
    refine LinearIsometryEquiv.ext fun f => ?_
    show mk (g * h)⁻¹ • f = mk g⁻¹ • mk h⁻¹ • f
    rw [smul_smul, ← mk_mul, mul_inv_rev]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem rho2_apply (g : G) (f : Lp ℝ 2 μ) : rho2 μ g f = mk g⁻¹ • f := rfl

omit [T2Space G] in
theorem continuous_rho2 (f : Lp ℝ 2 μ) : Continuous fun g => rho2 μ g f :=
  Continuous.smul (f := fun g : G => mk g⁻¹) (g := fun _ : G => f)
    (continuous_mk.comp continuous_inv) continuous_const

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] [IsHaarMeasure μ] in
theorem norm_toLp_sq {f : G → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx => ?_)
  simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem sqrt_sub_sq_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have h1 := Real.sqrt_nonneg a
  have h2 := Real.sqrt_nonneg b
  rcases le_total (Real.sqrt a) (Real.sqrt b) with h | h
  · rw [abs_of_nonpos (by nlinarith)]
    nlinarith
  · rw [abs_of_nonneg (by nlinarith)]
    nlinarith

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem integrable_sq_of_compact {f : G → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) μ :=
  (hf.memLp_of_hasCompactSupport (p := 2) hs).integrable_sq

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem hasCompactSupport_translate_sub {f : G → ℝ} (hs : HasCompactSupport f) (g : G) :
    HasCompactSupport (fun x => f (g⁻¹ * x) - f x) :=
  (hs.comp_homeomorph (Homeomorph.mulLeft g⁻¹)).sub hs

theorem exists_vector [μ.InnerRegular] (m : InvariantRUCMean G) {K : Set G} (hK : IsCompact K)
    (n : ℕ) : ∃ ξ : Lp ℝ 2 μ, ‖ξ‖ = 1 ∧ (∀ g ∈ K, ‖rho2 μ g ξ - ξ‖ ≤ (1 / 2) ^ n) ∧
      ∃ S : Set G, IsCompact S ∧ ∀ g ∉ S, 1 ≤ ‖rho2 μ g ξ - ξ‖ := by
  obtain ⟨ψ, hψ, hψK⟩ := reiter μ m hK (ε := (1 / 4) ^ n) (by positivity)
  obtain ⟨hψc, hψs, hψ0, hψ1⟩ := hψ
  let s : G → ℝ := fun x => Real.sqrt (ψ x)
  have hsc : Continuous s := Real.continuous_sqrt.comp hψc
  have hss : HasCompactSupport s := hψs.comp_left Real.sqrt_zero
  have hsL : MemLp s 2 μ := hsc.memLp_of_hasCompactSupport hss
  have htr : ∀ g : G, MemLp (fun x => s (g⁻¹ * x)) 2 μ := fun g =>
    (hsc.comp (continuous_const_mul g⁻¹)).memLp_of_hasCompactSupport
      (hss.comp_homeomorph (Homeomorph.mulLeft g⁻¹))
  have hdiff : ∀ g : G, rho2 μ g (hsL.toLp s) - hsL.toLp s =
      ((htr g).sub hsL).toLp ((fun x => s (g⁻¹ * x)) - s) := fun g => by
    rw [MemLp.toLp_sub (htr g) hsL, rho2_apply, mk_smul_toLp]
    rfl
  have hnorm : ∀ g : G, ‖rho2 μ g (hsL.toLp s) - hsL.toLp s‖ ^ 2 =
      ∫ x, (s (g⁻¹ * x) - s x) ^ 2 ∂μ := fun g => by
    rw [hdiff]
    exact norm_toLp_sq μ _
  have hint_sq : ∀ g : G, Integrable (fun x => (s (g⁻¹ * x) - s x) ^ 2) μ := fun g =>
    integrable_sq_of_compact μ (f := fun x => s (g⁻¹ * x) - s x)
      ((hsc.comp (continuous_const_mul g⁻¹)).sub hsc) (hasCompactSupport_translate_sub hss g)
  have hψint : Integrable ψ μ := hψc.integrable_of_hasCompactSupport hψs
  refine ⟨hsL.toLp s, ?_, fun g hg => ?_, ?_⟩
  · have h := norm_toLp_sq μ hsL
    have h' : ∫ x, s x ^ 2 ∂μ = 1 := by
      simp only [s, Real.sq_sqrt (hψ0 _)]
      exact hψ1
    rw [h'] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [h, one_pow])
  · have h1 : ‖rho2 μ g (hsL.toLp s) - hsL.toLp s‖ ^ 2 ≤ ((1 / 2) ^ n) ^ 2 := by
      rw [hnorm]
      calc ∫ x, (s (g⁻¹ * x) - s x) ^ 2 ∂μ ≤ ∫ x, |ψ (g⁻¹ * x) - ψ x| ∂μ := by
            refine integral_mono (hint_sq g) ?_ fun x => sqrt_sub_sq_le _ _ (hψ0 _) (hψ0 _)
            exact ((hψint.comp_mul_left g⁻¹).sub hψint).abs
        _ ≤ (1 / 4) ^ n := hψK g hg
        _ = ((1 / 2) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  · refine ⟨tsupport ψ * (tsupport ψ)⁻¹, hψs.isCompact.mul hψs.isCompact.inv, fun g hg => ?_⟩
    have hzero : ∀ x, ψ (g⁻¹ * x) * ψ x = 0 := fun x => by
      by_contra hne
      have ha : ψ (g⁻¹ * x) ≠ 0 := left_ne_zero_of_mul hne
      have hb : ψ x ≠ 0 := right_ne_zero_of_mul hne
      refine hg ⟨x, subset_tsupport _ hb, (g⁻¹ * x)⁻¹, ?_, ?_⟩
      · rw [Set.mem_inv, inv_inv]
        exact subset_tsupport _ ha
      · simp
    have hpt : ∀ x, (s (g⁻¹ * x) - s x) ^ 2 = ψ (g⁻¹ * x) + ψ x := fun x => by
      rcases mul_eq_zero.1 (hzero x) with h | h
      · simp only [s, h, Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt (hψ0 x), zero_add]
      · simp only [s, h, Real.sqrt_zero, sub_zero, Real.sq_sqrt (hψ0 _), add_zero]
    have h2 : ‖rho2 μ g (hsL.toLp s) - hsL.toLp s‖ ^ 2 = 2 := by
      rw [hnorm]
      simp_rw [hpt]
      rw [integral_add (hψint.comp_mul_left g⁻¹) hψint,
        integral_mul_left_eq_self (fun x => ψ x) g⁻¹, hψ1]
      norm_num
    nlinarith [norm_nonneg (rho2 μ g (hsL.toLp s) - hsL.toLp s)]

end L2

universe u

theorem haagerup {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (m : InvariantRUCMean G) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (π : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H),
      (∀ g h, b (g * h) = π g (b h) + b g) ∧ Continuous b ∧ (∀ v, Continuous fun g => π g v) ∧
        Tendsto (fun g => ‖b g‖) (cocompact G) atTop := by
  let μ : Measure G := Measure.haar
  let K : CompactExhaustion G := default
  choose ξ hξ1 hξK hξS using fun n => exists_vector μ m (K.isCompact n) n
  obtain ⟨π, b, h1, h2, h3, h4⟩ :=
    haagerup_of_vectors K (rho2 μ) (continuous_rho2 μ) ξ hξ1 hξK hξS
  exact ⟨_, inferInstance, inferInstance, inferInstance, π, b, h1, h2, h3, h4⟩

end Bost.Amenable
