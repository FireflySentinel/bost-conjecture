module

public import Definitions.Analytic.CrossedInvolution
public import Definitions.LocallyCompact.StronglyContinuous
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Algebra.Support

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise

namespace Bost.Asymptotic

variable {G C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra C]
  (γ : IsometricAction ℂ G C) [γ.StronglyContinuous] (μ : Measure G) [IsHaarMeasure μ]

def mollify (h : G → ℝ) (c : C) : C := ∫ g, h g • γ g c ∂μ

omit [IsTopologicalGroup G] in
theorem integrable_mollify (h : G → ℝ) (hc : Continuous h) (hs : HasCompactSupport h) (c : C) :
    Integrable (fun g => h g • γ g c) μ :=
  (hc.smul (IsometricAction.StronglyContinuous.continuous_orbit (α := γ) c)).integrable_of_hasCompactSupport
    hs.smul_right

omit [IsTopologicalGroup G] in
theorem mollify_sub_le (h : G → ℝ) (hc : Continuous h) (hs : HasCompactSupport h) (c d : C) :
    ‖mollify γ μ h c - mollify γ μ h d‖ ≤ (∫ g, ‖h g‖ ∂μ) * ‖c - d‖ := by
  rw [mollify, mollify, ← integral_sub (integrable_mollify γ μ h hc hs c)
    (integrable_mollify γ μ h hc hs d), ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hc.norm.integrable_of_hasCompactSupport hs.norm).mul_const _)
    (Eventually.of_forall fun g => ?_)
  rw [← smul_sub, ← map_sub, norm_smul, γ.norm_toMonoidHom]

omit [IsTopologicalGroup G] in
theorem continuous_mollify (h : G → ℝ) (hc : Continuous h) (hs : HasCompactSupport h) :
    Continuous (mollify γ μ h) :=
  (LipschitzWith.of_dist_le_mul (K := (∫ g, ‖h g‖ ∂μ).toNNReal) fun c d => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (integral_nonneg fun _ => norm_nonneg _)]
    exact mollify_sub_le γ μ h hc hs c d).continuous

omit [γ.StronglyContinuous] in
theorem translate_mollify (h : G → ℝ) (k : G) (c : C) :
    γ k (mollify γ μ h c) = mollify γ μ (fun g => h (k⁻¹ * g)) c := by
  let L : C →ₗᵢ[ℂ] C :=
    { toFun := γ k
      map_add' := map_add (γ k)
      map_smul' := γ.smul_toMonoidHom k
      norm_map' := γ.norm_toMonoidHom k }
  have hL (x : C) : L x = γ k x := rfl
  rw [mollify, mollify, ← integral_mul_left_eq_self (μ := μ)
    (fun g => h (k⁻¹ * g) • γ g c) k, ← hL, ← L.integral_comp_comm]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  change L (h g • γ g c) = h (k⁻¹ * (k * g)) • γ (k * g) c
  rw [← Complex.coe_smul (h g), L.map_smul, Complex.coe_smul, inv_mul_cancel_left, hL]
  exact congrArg (h g • ·) (DFunLike.congr_fun (map_mul γ.toMonoidHom k g) c).symm

theorem tendsto_translate_mollify [LocallyCompactSpace G] (h : G → ℝ) (hc : Continuous h)
    (hs : HasCompactSupport h) {M : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in 𝓝 (1 : G), ∀ c : C, ‖c‖ ≤ M → ‖γ k (mollify γ μ h c) - mollify γ μ h c‖ < ε := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  let S : Set G := K * tsupport h ∪ tsupport h
  have hS : IsCompact S := (hK.mul hs).union hs
  have h1K : (1 : G) ∈ K := mem_of_mem_nhds hK1
  have hvol : μ.real S * (M ⊔ 0) ≥ 0 := mul_nonneg measureReal_nonneg le_sup_right
  let δ := ε / (μ.real S * (M ⊔ 0) + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hu : ∀ᶠ k in 𝓝 (1 : G), ∀ g ∈ S, ‖h (k⁻¹ * g) - h g‖ < δ := by
    apply hS.eventually_forall_of_forall_eventually
    intro g _
    have hf : Continuous fun z : G × G => ‖h (z.1⁻¹ * z.2) - h z.2‖ :=
      ((hc.comp (continuous_fst.inv.mul continuous_snd)).sub (hc.comp continuous_snd)).norm
    refine hf.continuousAt.eventually_lt continuousAt_const ?_
    change ‖h (1⁻¹ * g) - h g‖ < δ
    rwa [inv_one, one_mul, sub_self, norm_zero]
  filter_upwards [hu, hK1] with k hk hkK c hcM
  have hc' : Continuous fun g => h (k⁻¹ * g) := hc.comp (continuous_const.mul continuous_id)
  have hs' : HasCompactSupport fun g => h (k⁻¹ * g) := hs.comp_homeomorph (Homeomorph.mulLeft k⁻¹)
  rw [translate_mollify, mollify, mollify, ← integral_sub (integrable_mollify γ μ _ hc' hs' c)
    (integrable_mollify γ μ h hc hs c)]
  have hzero : ∀ g ∉ S, h (k⁻¹ * g) • γ g c - h g • γ g c = 0 := by
    intro g hg
    have h1 : h g = 0 := image_eq_zero_of_notMem_tsupport fun hg' => hg (Or.inr hg')
    have h2 : h (k⁻¹ * g) = 0 := image_eq_zero_of_notMem_tsupport fun hg' =>
      hg (Or.inl ⟨k, hkK, k⁻¹ * g, hg', mul_inv_cancel_left k g⟩)
    rw [h1, h2, sub_self]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hb : ∀ g ∈ S, ‖h (k⁻¹ * g) • γ g c - h g • γ g c‖ ≤ δ * (M ⊔ 0) := fun g hg => by
    rw [← sub_smul, norm_smul, γ.norm_toMonoidHom]
    exact mul_le_mul (hk g hg).le (hcM.trans le_sup_left) (norm_nonneg _) hδ.le
  refine (norm_setIntegral_le_of_norm_le_const hS.measure_lt_top hb).trans_lt ?_
  have h : δ * (μ.real S * (M ⊔ 0) + 1) = ε := div_mul_cancel₀ ε (by linarith)
  nlinarith

theorem exists_mollifier [LocallyCompactSpace G] [T2Space G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ h : G → ℝ, Continuous h ∧ HasCompactSupport h ∧ (∀ g, 0 ≤ h g) ∧ tsupport h ⊆ U ∧
      ∫ g, h g ∂μ = 1 := by
  obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.mp hU
  obtain ⟨f, hf1, hfc, hfs, hfr⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_singleton (x := (1 : G))) hVo
      (singleton_subset_iff.mpr h1V)
  have hfi : Integrable f μ := f.continuous.integrable_of_hasCompactSupport hfc
  have hpos : 0 < ∫ g, f g ∂μ :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hfc (fun g => (hfr g).1)
      (x := 1) (by
        rw [hf1 (mem_singleton 1)]
        exact one_ne_zero)
  refine ⟨fun g => (∫ g, f g ∂μ)⁻¹ * f g, continuous_const.mul f.continuous,
    (show HasCompactSupport f from hfc).mul_left,
    fun g => mul_nonneg (inv_nonneg.mpr hpos.le) (hfr g).1,
    (tsupport_mul_subset_right).trans (hfs.trans hVU), ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

omit [IsTopologicalGroup G] in
theorem tendsto_mollify_sub [LocallyCompactSpace G] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (h : G → ℝ) (hc : Continuous h) (hs : HasCompactSupport h)
    (h0 : ∀ g, 0 ≤ h g) (h1 : ∫ g, h g ∂μ = 1) (y : ι → C) {M : ℝ} (hM : ∀ i, ‖y i‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ g ∈ tsupport h, ∀ᶠ i in l, ‖γ g (y i) - y i‖ ≤ ε) :
    ∀ᶠ i in l, ‖mollify γ μ h (y i) - y i‖ < 2 * ε := by
  have hhi : Integrable h μ := hc.integrable_of_hasCompactSupport hs
  let e (i : ι) (g : G) := h g * max (‖γ g (y i) - y i‖ - ε) 0
  have hec (i : ι) : Continuous (e i) :=
    hc.mul (((IsometricAction.StronglyContinuous.continuous_orbit (α := γ) (y i)).sub
      continuous_const).norm.sub continuous_const |>.max continuous_const)
  have hbound (i : ι) (g : G) : ‖e i g‖ ≤ h g * (M + M) := by
    rw [Real.norm_of_nonneg (mul_nonneg (h0 g) (le_max_right _ _))]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (add_nonneg ((norm_nonneg _).trans (hM i))
      ((norm_nonneg _).trans (hM i)))) (h0 g)
    have h2 := norm_sub_le (γ g (y i)) (y i)
    rw [γ.norm_toMonoidHom] at h2
    linarith [hM i]
  have hlim : Tendsto (fun i => ∫ g, e i g ∂μ) l (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun g => h g * (M + M))
      (Eventually.of_forall fun i => (hec i).aestronglyMeasurable)
      (Eventually.of_forall fun i => Eventually.of_forall (hbound i)) (hhi.mul_const _)
      (Eventually.of_forall fun g => ?_)
    by_cases hg : g ∈ tsupport h
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsmall g hg] with i hi
      change 0 = h g * max (‖γ g (y i) - y i‖ - ε) 0
      rw [max_eq_right (sub_nonpos.mpr hi), mul_zero]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
      change 0 = h g * _
      rw [image_eq_zero_of_notMem_tsupport hg, zero_mul]
  rw [integral_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hε] with i hi
  have hei : Integrable (e i) μ := (hec i).integrable_of_hasCompactSupport hs.mul_right
  have hsplit : mollify γ μ h (y i) - y i = ∫ g, h g • (γ g (y i) - y i) ∂μ := by
    simp only [smul_sub]
    rw [integral_sub (integrable_mollify γ μ h hc hs (y i)) (hhi.smul_const _), integral_smul_const,
      h1, one_smul]
    rfl
  rw [hsplit]
  have hle : ‖∫ g, h g • (γ g (y i) - y i) ∂μ‖ ≤ ∫ g, (e i g + h g * ε) ∂μ := by
    refine norm_integral_le_of_norm_le (hei.add (hhi.mul_const _)) (Eventually.of_forall fun g => ?_)
    rw [norm_smul, Real.norm_of_nonneg (h0 g)]
    change _ ≤ h g * max (‖γ g (y i) - y i‖ - ε) 0 + h g * ε
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (h0 g)
    linarith [le_max_left (‖γ g (y i) - y i‖ - ε) 0]
  refine hle.trans_lt ?_
  rw [integral_add hei (hhi.mul_const _), integral_mul_const, h1, one_mul]
  linarith

omit [IsTopologicalGroup G] in
theorem exists_mollifyCLM (h : G → ℝ) (hhc : Continuous h) (hhs : HasCompactSupport h) :
    ∃ L : C →L[ℝ] C, ∀ c, L c = mollify γ μ h c := by
  refine ⟨LinearMap.mkContinuous
    { toFun := mollify γ μ h
      map_add' := fun c d => by
        simp only [mollify, map_add, smul_add]
        exact integral_add (integrable_mollify γ μ h hhc hhs c) (integrable_mollify γ μ h hhc hhs d)
      map_smul' := fun r c => by
        simp only [mollify, RingHom.id_apply]
        rw [← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        change h g • γ g (r • c) = r • h g • γ g c
        rw [← Complex.coe_smul r c, γ.smul_toMonoidHom, Complex.coe_smul, smul_comm] }
    (∫ g, ‖h g‖ ∂μ) fun c => ?_, fun c => rfl⟩
  have h0 : mollify γ μ h 0 = 0 := by
    simp only [mollify, map_zero, smul_zero, integral_zero]
  have h := mollify_sub_le γ μ h hhc hhs c 0
  rwa [h0, sub_zero, sub_zero] at h

end Bost.Asymptotic
