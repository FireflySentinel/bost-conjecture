module

public import Bost.LocallyCompact.InvariantMean
public import Bost.LocallyCompact.HaarModular
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

noncomputable section
open scoped Pointwise NNReal BoundedContinuousFunction
open Filter Set MeasureTheory MeasureTheory.Measure Topology Bost.Analytic

namespace Bost.Amenable

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable (μ : Measure G) [IsHaarMeasure μ]

omit [LocallyCompactSpace G] in
theorem tendsto_integral_of_support {Φ : G → G → ℝ} (hΦ : Continuous (Function.uncurry Φ))
    {V K : Set G} (hV : V ∈ 𝓝 (1 : G)) (hVc : IsCompact V) (hK : IsCompact K)
    (hs : ∀ p ∈ V, ∀ x, Φ p x ≠ 0 → x ∈ K) :
    Tendsto (fun p => ∫ x, Φ p x ∂μ) (𝓝 1) (𝓝 (∫ x, Φ 1 x ∂μ)) := by
  obtain ⟨B, hB⟩ := (hVc.prod hK).exists_bound_of_continuousOn hΦ.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => B)
    (Eventually.of_forall fun p =>
      (hΦ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet)
    (ae_of_all _ fun x => (hΦ.comp (continuous_id.prodMk continuous_const)).tendsto 1)
  filter_upwards [hV] with p hp
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact hB (p, x) ⟨hp, hx⟩
  · rw [indicator_of_notMem hx]
    have h0 : Φ p x = 0 := by
      by_contra h
      exact hx (hs p hp x h)
    simp [h0]

def leftAvg (φ F : G → ℝ) (x : G) : ℝ := ∫ k, φ k * F (k * x) ∂μ

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem integrable_mul_comp {ψ F : G → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hF : Continuous F) (b : G) : Integrable (fun k => ψ k * F (k * b)) μ :=
  (hψ.mul (hF.comp (continuous_mul_const b))).integrable_of_hasCompactSupport hψs.mul_right

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem abs_leftAvg_le {φ F : G → ℝ} (hφ : Continuous φ) (hφs : HasCompactSupport φ) {C : ℝ}
    (hC : ∀ x, |F x| ≤ C) (x : G) : |leftAvg μ φ F x| ≤ C * ∫ k, |φ k| ∂μ := by
  have hint : Integrable φ μ := hφ.integrable_of_hasCompactSupport hφs
  have h := norm_integral_le_of_norm_le (hint.abs.mul_const C)
    (ae_of_all μ fun k => (show ‖φ k * F (k * x)‖ ≤ |φ k| * C by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)))
  rw [integral_mul_const, mul_comm] at h
  exact h

omit [T2Space G] [SecondCountableTopology G] in
theorem leftAvg_mul_left [μ.InnerRegular] (φ F : G → ℝ) (h y : G) :
    leftAvg μ φ F (h * y) = (modularCharacterFun h : ℝ) * ∫ k, φ (k * h⁻¹) * F (k * y) ∂μ := by
  have hm := map_right_mul_eq_modularCharacterFun_smul μ h
  have hc : (⇑(MeasurableEquiv.mulRight h) : G → G) = fun x => x * h := rfl
  have he := integral_map_equiv (μ := μ) (MeasurableEquiv.mulRight h)
    (fun k => φ (k * h⁻¹) * F (k * y))
  rw [hc, hm, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at he
  rw [he]
  simp only [leftAvg, mul_assoc, mul_inv_cancel, mul_one]

theorem bru_leftAvg [μ.InnerRegular] {φ F : G → ℝ} (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (hF : Continuous F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) : BoundedRightUniform (leftAvg μ φ F) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1)
  refine ⟨⟨C * ∫ k, |φ k| ∂μ, abs_leftAvg_le μ hφ hφs hC⟩, fun ε hε => ?_⟩
  let Δ : G → ℝ := fun h => (modularCharacterFun h : ℝ)
  have hΔ : Continuous Δ := NNReal.continuous_coe.comp (Bost.LocallyCompact.continuous_modularCharacter μ)
  have hΔ1 : Δ 1 = 1 := by simp [Δ, modularCharacterFun_map_one]
  obtain ⟨V, hVc, hV⟩ := exists_compact_mem_nhds (1 : G)
  have hcont : Continuous (Function.uncurry fun (h k : G) => |Δ h * φ (k * h⁻¹) - φ k|) :=
    ((hΔ.comp continuous_fst).mul (hφ.comp (continuous_snd.mul continuous_fst.inv))
      |>.sub (hφ.comp continuous_snd)).abs
  have hT := tendsto_integral_of_support μ hcont hV hVc (hφs.isCompact.mul hVc) (by
    intro p hp k hk
    by_cases h0 : φ k = 0
    · have h1 : φ (k * p⁻¹) ≠ 0 := by
        intro h1
        apply hk
        simp [h0, h1]
      exact ⟨k * p⁻¹, subset_tsupport _ h1, p, hp, inv_mul_cancel_right k p⟩
    · exact ⟨k, subset_tsupport _ h0, 1, mem_of_mem_nhds hV, mul_one k⟩)
  have hT0 : ∫ x, |Δ 1 * φ (x * 1⁻¹) - φ x| ∂μ = 0 := by simp [hΔ1]
  rw [hT0] at hT
  have hpos : 0 < ε / (C + 1) := div_pos hε (by linarith)
  filter_upwards [hT.eventually (gt_mem_nhds hpos)] with h hh y
  rw [leftAvg_mul_left μ φ F h y, leftAvg]
  have hi1 : Integrable (fun k => φ (k * h⁻¹) * F (k * y)) μ :=
    integrable_mul_comp μ (hφ.comp (continuous_mul_const h⁻¹))
      (hφs.comp_homeomorph (Homeomorph.mulRight h⁻¹)) hF y
  have hi2 : Integrable (fun k => φ k * F (k * y)) μ := integrable_mul_comp μ hφ hφs hF y
  rw [← integral_const_mul, ← integral_sub (hi1.const_mul _) hi2]
  have hb := norm_integral_le_of_norm_le
    ((show Integrable (fun k => |Δ h * φ (k * h⁻¹) - φ k|) μ from
      ((hcont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (((hφs.comp_homeomorph (Homeomorph.mulRight h⁻¹)).mul_left (f := fun _ => Δ h)).sub hφs).abs)).mul_const C)
    (ae_of_all μ fun k => (show ‖Δ h * (φ (k * h⁻¹) * F (k * y)) - φ k * F (k * y)‖ ≤
        |Δ h * φ (k * h⁻¹) - φ k| * C by
      rw [Real.norm_eq_abs, show Δ h * (φ (k * h⁻¹) * F (k * y)) - φ k * F (k * y) =
        (Δ h * φ (k * h⁻¹) - φ k) * F (k * y) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)))
  rw [integral_mul_const, Real.norm_eq_abs] at hb
  refine hb.trans ?_
  calc (∫ k, |Δ h * φ (k * h⁻¹) - φ k| ∂μ) * C ≤ ε / (C + 1) * C :=
        mul_le_mul_of_nonneg_right hh.le hC0
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith

def bruSubmodule : Submodule ℝ (G →ᵇ ℝ) where
  carrier := {f | BoundedRightUniform (⇑f)}
  add_mem' {_ _} hf hg := hf.add hg
  zero_mem' := BoundedRightUniform.const 0
  smul_mem' c _ hf := hf.smul c

def meanCLM (m : InvariantRUCMean G) : StrongDual ℝ (bruSubmodule (G := G)) :=
  LinearMap.mkContinuous
    { toFun := fun f : bruSubmodule (G := G) => m.eval f.1
      map_add' := fun f g : bruSubmodule (G := G) => m.add f.2 g.2
      map_smul' := fun c (f : bruSubmodule (G := G)) => m.smul c f.2 }
    1 (fun f => by
      rw [one_mul, Real.norm_eq_abs]
      exact m.abs_eval_le f.2 fun x => by
        rw [← Real.norm_eq_abs]
        exact f.1.norm_coe_le_norm x)

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
theorem continuous_translate {H : G →ᵇ ℝ} (hH : BoundedRightUniform ⇑H) :
    Continuous fun k : G => H.compContinuous (ContinuousMap.mulLeft k) := by
  refine continuous_iff_continuousAt.2 fun k₀ => ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : Tendsto (fun k : G => k * k₀⁻¹) (𝓝 k₀) (𝓝 1) := by
    simpa using (continuous_mul_const k₀⁻¹).tendsto k₀
  filter_upwards [h1.eventually (hH.uniform (ε / 2) (half_pos hε))] with k hk
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun x => ?_)
    (half_lt_self hε)
  have h2 := hk (k₀ * x)
  simpa [Real.dist_eq, mul_assoc] using h2

theorem mean_leftAvg [μ.InnerRegular] (m : InvariantRUCMean G) {φ H : G → ℝ} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) (hφ1 : ∫ k, φ k ∂μ = 1) (hH : BoundedRightUniform H) :
    m.eval (leftAvg μ φ H) = m.eval H := by
  obtain ⟨C, hC⟩ := hH.bounded
  let Hb : G →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨H, hH.continuous⟩ (2 * C) (fun x y => by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    linarith [abs_sub (H x) (H y), hC x, hC y])
  have hHb : BoundedRightUniform ⇑Hb := hH
  let T : G → G →ᵇ ℝ := fun k => Hb.compContinuous (ContinuousMap.mulLeft k)
  have hT : Continuous T := continuous_translate hHb
  have hint : Integrable φ μ := hφ.integrable_of_hasCompactSupport hφs
  have hInt : Integrable (fun k => φ k • T k) μ :=
    Integrable.mono' (hint.norm.mul_const ‖Hb‖) (hφ.smul hT).aestronglyMeasurable
      (ae_of_all _ fun k => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (Hb.norm_compContinuous_le _) (norm_nonneg _))
  let I : G →ᵇ ℝ := ∫ k, φ k • T k ∂μ
  have hI : ⇑I = leftAvg μ φ H := by
    funext x
    have h := (BoundedContinuousFunction.evalCLM ℝ x).integral_comp_comm hInt
    simpa [I, T, Hb, leftAvg] using h.symm
  have hIb : I ∈ bruSubmodule (G := G) := by
    show BoundedRightUniform ⇑I
    rw [hI]
    exact bru_leftAvg μ hφ hφs hH.continuous hC
  obtain ⟨m', hm', -⟩ := exists_extension_norm_eq (bruSubmodule (G := G)) (meanCLM m)
  have hTk : ∀ k, m' (T k) = m.eval H := fun k => by
    have h := hm' ⟨T k, hH.translate k⟩
    rw [h]
    simp only [meanCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact m.left_invariant k hH
  calc m.eval (leftAvg μ φ H) = meanCLM m ⟨I, hIb⟩ := by
        simp only [meanCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, hI]
    _ = m' I := (hm' _).symm
    _ = ∫ k, m' (φ k • T k) ∂μ := (m'.integral_comp_comm hInt).symm
    _ = ∫ k, φ k * m.eval H ∂μ := by simp [hTk]
    _ = m.eval H := by rw [integral_mul_const, hφ1, one_mul]

omit [T2Space G] in
theorem leftAvg_leftAvg {χ ψ F : G → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ)
    (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) (hF : Continuous F) {C : ℝ}
    (hC : ∀ x, |F x| ≤ C) (x : G) :
    leftAvg μ ψ (leftAvg μ χ F) x = ∫ k, χ k * ∫ j, ψ (k⁻¹ * j) * F (j * x) ∂μ ∂μ := by
  have hχi : Integrable χ μ := hχ.integrable_of_hasCompactSupport hχs
  have hψi : Integrable ψ μ := hψ.integrable_of_hasCompactSupport hψs
  have hprod : Integrable (Function.uncurry fun j k => ψ j * (χ k * F (k * (j * x))))
      (μ.prod μ) := by
    refine Integrable.mono' ((hψi.norm.mul_prod hχi.norm).mul_const C) ?_ (ae_of_all _ fun z => ?_)
    · exact (((hψ.comp continuous_fst).mul ((hχ.comp continuous_snd).mul
        (hF.comp (continuous_snd.mul (continuous_fst.mul continuous_const)))))).aestronglyMeasurable
    · rcases z with ⟨a, b⟩
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hswap := integral_integral_swap hprod
  simp only [leftAvg]
  simp_rw [← integral_const_mul]
  rw [hswap]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have h := integral_mul_left_eq_self (μ := μ) (fun j => χ k * (ψ (k⁻¹ * j) * F (j * x))) k
  simp only [inv_mul_cancel_left, mul_assoc] at h
  dsimp only
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun j => ?_)
  ring

theorem tendsto_translate_integral {χ : G → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) :
    Tendsto (fun k => ∫ j, |χ (k⁻¹ * j) - χ j| ∂μ) (𝓝 1) (𝓝 0) := by
  obtain ⟨V, hVc, hV⟩ := exists_compact_mem_nhds (1 : G)
  have hcont : Continuous (Function.uncurry fun (k j : G) => |χ (k⁻¹ * j) - χ j|) :=
    ((hχ.comp (continuous_fst.inv.mul continuous_snd)).sub (hχ.comp continuous_snd)).abs
  have hT := tendsto_integral_of_support μ hcont hV hVc (hVc.mul hχs.isCompact) (by
    intro p hp j hj
    by_cases h0 : χ j = 0
    · have h1 : χ (p⁻¹ * j) ≠ 0 := by
        intro h1
        apply hj
        simp [h0, h1]
      exact ⟨p, hp, p⁻¹ * j, subset_tsupport _ h1, mul_inv_cancel_left p j⟩
    · exact ⟨1, mem_of_mem_nhds hV, j, subset_tsupport _ h0, one_mul j⟩)
  simpa using hT

omit [T2Space G] in
theorem abs_leftAvg_leftAvg_sub_le {χ u F : G → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ)
    (hu : Continuous u) (hus : HasCompactSupport u) (hu0 : 0 ≤ u) (hu1 : ∫ k, u k ∂μ = 1)
    {ε : ℝ} (huε : ∀ k, u k ≠ 0 → ∫ j, |χ (k⁻¹ * j) - χ j| ∂μ ≤ ε)
    (hF : Continuous F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) (x : G) :
    |leftAvg μ χ (leftAvg μ u F) x - leftAvg μ χ F x| ≤ C * ε := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1)
  have hui : Integrable u μ := hu.integrable_of_hasCompactSupport hus
  have hχi : Integrable χ μ := hχ.integrable_of_hasCompactSupport hχs
  rw [leftAvg_leftAvg μ hu hus hχ hχs hF hC x]
  set I : G → ℝ := fun k => ∫ j, χ (k⁻¹ * j) * F (j * x) ∂μ with hIdef
  have hIb : ∀ k, |I k| ≤ C * ∫ j, |χ j| ∂μ := fun k => by
    have h := norm_integral_le_of_norm_le ((hχi.abs.comp_mul_left k⁻¹).mul_const C)
      (ae_of_all μ fun j => (show ‖χ (k⁻¹ * j) * F (j * x)‖ ≤ |χ (k⁻¹ * j)| * C by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)))
    rw [integral_mul_const, Real.norm_eq_abs,
      integral_mul_left_eq_self (μ := μ) (fun j => |χ j|) k⁻¹, mul_comm] at h
    exact h
  have hImeas : AEStronglyMeasurable I μ :=
    (show AEStronglyMeasurable (Function.uncurry fun k j => χ (k⁻¹ * j) * F (j * x)) (μ.prod μ) from
      ((hχ.comp (continuous_fst.inv.mul continuous_snd)).mul
        (hF.comp (continuous_snd.mul continuous_const))).aestronglyMeasurable).integral_prod_right'
  have hIi : Integrable (fun k => u k * I k) μ :=
    Integrable.mono' (hui.norm.mul_const (C * ∫ j, |χ j| ∂μ)) (hu.aestronglyMeasurable.mul hImeas)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hIb k) (abs_nonneg _))
  have hc : leftAvg μ χ F x = ∫ k, u k * leftAvg μ χ F x ∂μ := by
    rw [integral_mul_const, hu1, one_mul]
  rw [hc, ← integral_sub hIi (hui.mul_const _)]
  have hb := norm_integral_le_of_norm_le (hui.mul_const (C * ε))
    (ae_of_all μ fun k => (show ‖u k * I k - u k * leftAvg μ χ F x‖ ≤ u k * (C * ε) by
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu0 k)]
      by_cases hk : u k = 0
      · simp [hk]
      refine mul_le_mul_of_nonneg_left ?_ (hu0 k)
      have hi1 : Integrable (fun j => χ (k⁻¹ * j) * F (j * x)) μ :=
        integrable_mul_comp μ (hχ.comp (continuous_const_mul k⁻¹))
          (hχs.comp_homeomorph (Homeomorph.mulLeft k⁻¹)) hF x
      have hi2 : Integrable (fun j => χ j * F (j * x)) μ := integrable_mul_comp μ hχ hχs hF x
      have hd := norm_integral_le_of_norm_le
        (((hχ.comp (continuous_const_mul k⁻¹)).sub hχ).abs.integrable_of_hasCompactSupport
          ((hχs.comp_homeomorph (Homeomorph.mulLeft k⁻¹)).sub hχs).abs |>.mul_const C)
        (ae_of_all μ fun j => (show ‖χ (k⁻¹ * j) * F (j * x) - χ j * F (j * x)‖ ≤
            |χ (k⁻¹ * j) - χ j| * C by
          rw [← sub_mul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)))
      rw [integral_mul_const, Real.norm_eq_abs, integral_sub hi1 hi2] at hd
      refine hd.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (huε k hk) hC0))
  rw [integral_mul_const, hu1, one_mul, Real.norm_eq_abs] at hb
  exact hb

omit [T2Space G] [SecondCountableTopology G] in
theorem exists_density_support (W : Set G) (hW : W ∈ 𝓝 (1 : G)) :
    ∃ u : G → ℝ, Continuous u ∧ HasCompactSupport u ∧ 0 ≤ u ∧ ∫ k, u k ∂μ = 1 ∧
      ∀ k, u k ≠ 0 → k ∈ W := by
  obtain ⟨U, hUW, hUo, hU1⟩ := mem_nhds_iff.1 hW
  obtain ⟨f, hf1, hf0, hfs, hfI⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : G)))
    hUo.isClosed_compl (disjoint_singleton_left.2 (fun h => h hU1))
  have hfpos : 0 < ∫ k, f k ∂μ :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hfs (fun k => (hfI k).1)
      (by rw [hf1 rfl]; exact one_ne_zero)
  refine ⟨fun k => f k * (∫ k, f k ∂μ)⁻¹, f.continuous.mul continuous_const, hfs.mul_right,
    fun k => ?_, ?_, ?_⟩
  · exact mul_nonneg (hfI k).1 (inv_nonneg.2 hfpos.le)
  · rw [integral_mul_const, mul_inv_cancel₀ hfpos.ne']
  · intro k hk
    by_contra hkW
    apply hk
    show f k * _ = 0
    rw [hf0 (fun h => hkW (hUW h)), Pi.zero_apply, zero_mul]

theorem mean_leftAvg_eq [μ.InnerRegular] (m : InvariantRUCMean G) {χ χ' F : G → ℝ}
    (hχ : Continuous χ) (hχs : HasCompactSupport χ) (hχ1 : ∫ k, χ k ∂μ = 1)
    (hχ' : Continuous χ') (hχs' : HasCompactSupport χ') (hχ1' : ∫ k, χ' k ∂μ = 1)
    (hF : Continuous F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    m.eval (leftAvg μ χ F) = m.eval (leftAvg μ χ' F) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1)
  have key : ∀ ε > 0, |m.eval (leftAvg μ χ F) - m.eval (leftAvg μ χ' F)| ≤ 2 * (C * ε) := by
    intro ε hε
    have hW := (tendsto_translate_integral μ hχ hχs).eventually (gt_mem_nhds hε) |>.and
      ((tendsto_translate_integral μ hχ' hχs').eventually (gt_mem_nhds hε))
    obtain ⟨u, hu, hus, hu0, hu1, huW⟩ := exists_density_support μ _ hW
    have hAu := bru_leftAvg μ hu hus hF hC
    have hAub : ∀ x, |leftAvg μ u F x| ≤ C * ∫ k, |u k| ∂μ := abs_leftAvg_le μ hu hus hC
    have hside : ∀ {ψ : G → ℝ}, Continuous ψ → HasCompactSupport ψ → ∫ k, ψ k ∂μ = 1 →
        (∀ k, u k ≠ 0 → ∫ j, |ψ (k⁻¹ * j) - ψ j| ∂μ ≤ ε) →
        |m.eval (leftAvg μ u F) - m.eval (leftAvg μ ψ F)| ≤ C * ε := by
      intro ψ hψ hψs hψ1 hψε
      rw [← mean_leftAvg μ m hψ hψs hψ1 hAu]
      exact m.abs_eval_sub_le (bru_leftAvg μ hψ hψs hAu.continuous hAub)
        (bru_leftAvg μ hψ hψs hF hC)
        (abs_leftAvg_leftAvg_sub_le μ hψ hψs hu hus hu0 hu1 hψε hF hC)
    have h1 := hside hχ hχs hχ1 fun k hk => (huW k hk).1.le
    have h2 := hside hχ' hχs' hχ1' fun k hk => (huW k hk).2.le
    calc |m.eval (leftAvg μ χ F) - m.eval (leftAvg μ χ' F)|
        ≤ |m.eval (leftAvg μ u F) - m.eval (leftAvg μ χ F)| +
          |m.eval (leftAvg μ u F) - m.eval (leftAvg μ χ' F)| := by
          rw [abs_sub_comm (m.eval (leftAvg μ u F))]
          exact abs_sub_le _ _ _
      _ ≤ 2 * (C * ε) := by linarith
  by_contra hne
  have hpos : 0 < |m.eval (leftAvg μ χ F) - m.eval (leftAvg μ χ' F)| := abs_pos.2 (sub_ne_zero.2 hne)
  have h := key (|m.eval (leftAvg μ χ F) - m.eval (leftAvg μ χ' F)| / (4 * (C + 1)))
    (div_pos hpos (by linarith))
  have h4 : 2 * (C * (|m.eval (leftAvg μ χ F) - m.eval (leftAvg μ χ' F)| / (4 * (C + 1)))) <
      |m.eval (leftAvg μ χ F) - m.eval (leftAvg μ χ' F)| := by
    rw [mul_div_assoc', mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

end Bost.Amenable
