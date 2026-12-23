module

public import Bost.LocallyCompact.HaarApproximateIdentity
public import Bost.LocallyCompact.HaarCrossedProduct
public import Bost.LocallyCompact.RegularBanachPair
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise

namespace Bost.Corollaries

open LocallyCompact Analytic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

def densities (U : Set G) : Set C(G, ℝ) :=
  {p | HasCompactSupport p ∧ tsupport p ⊆ U ∧ (∀ g, 0 ≤ p g) ∧ (∫ g, p g ∂μ) = 1}

omit [Group G] [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [T2Space G] [BorelSpace G] [IsHaarMeasure μ] in
theorem densities_mono : Monotone (densities μ) := fun _ _ hUV _ ⟨h1, h2, h3, h4⟩ =>
  ⟨h1, h2.trans hUV, h3, h4⟩

def densityFilter : Filter C(G, ℝ) := (𝓝 (1 : G)).lift' (densities μ)

instance : (densityFilter μ).NeBot := (lift'_neBot_iff (densities_mono μ)).mpr fun U hU => by
  obtain ⟨p, hp, hpU, hp0, hp1⟩ := exists_haarProbabilityDensity μ isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hU)
  exact ⟨p, hp, hpU.trans interior_subset, hp0, hp1⟩

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [BorelSpace G] [IsHaarMeasure μ] in
theorem eventually_densityFilter {P : C(G, ℝ) → Prop} {U : Set G} (hU : U ∈ 𝓝 (1 : G))
    (h : ∀ p ∈ densities μ U, P p) : ∀ᶠ p in densityFilter μ, P p :=
  (eventually_lift'_iff (densities_mono μ)).mpr ⟨U, hU, h⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [SFinite μ]

theorem eventually_average_close (F : G × G → V) (hF : Continuous F)
    {K D : Set G} (hK : IsCompact K) (hKn : K ∈ 𝓝 (1 : G)) (hD : IsCompact D)
    (hS : ∀ g ∈ K, ∀ h ∉ D, F (g,h) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in densityFilter μ, Integrable (fun h => ‖(∫ g, p g • F (g,h) ∂μ) - F (1,h)‖) μ ∧
      (∫ h, ‖(∫ g, p g • F (g,h) ∂μ) - F (1,h)‖ ∂μ) ≤ ε := by
  have h1K : (1 : G) ∈ K := mem_of_mem_nhds hKn
  have heK : ∀ᶠ g in 𝓝 (1 : G), g ∈ K := hKn
  have hlimit := tendsto_weightedHaarDistance_of_compactSupport μ ContinuousLength.zero F hF 1 hD
    (heK.mono hS)
  have hb : ∀ᶠ g in 𝓝 (1 : G), (∫ h, ‖F (g,h) - F (1,h)‖ ∂μ) < ε := by
    simpa only [ContinuousLength.weight_zero, one_smul] using (tendsto_order.mp hlimit).2 ε hε
  refine eventually_densityFilter μ (heK.and hb) fun p ⟨hp, hpU, hp0, hp1⟩ => ?_
  have hpK : tsupport p ⊆ K := fun g hg => (hpU hg).1
  let Y (a : G × G) := p a.1 • (F a - F (1,a.2))
  have hYc : Continuous Y := (p.continuous.comp continuous_fst).smul
    (hF.sub (hF.comp (continuous_const.prodMk continuous_snd)))
  have hY0 {a : G × G} (ha : a ∉ K ×ˢ D) : Y a = 0 := by
    by_cases h : a.1 ∈ K
    · have ha' : a.2 ∉ D := fun hd => ha ⟨h,hd⟩
      simp only [Y, hS a.1 h a.2 ha', hS 1 h1K a.2 ha', sub_self, smul_zero]
    · have hp' : p a.1 = 0 := image_eq_zero_of_notMem_tsupport (fun h' => h (hpK h'))
      simp [Y, hp']
  have hY : Integrable Y (μ.prod μ) := hYc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro' (hK.prod hD) (hK.prod hD).isClosed (fun _ => hY0))
  have hpint : Integrable p μ := p.continuous.integrable_of_hasCompactSupport hp
  have heq (h : G) : (∫ g, p g • F (g,h) ∂μ) - F (1,h) = ∫ g, Y (g,h) ∂μ := by
    have hFint : Integrable (fun g => p g • F (g,h)) μ :=
      ((p.continuous).smul (hF.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro' hp isClosed_closure (fun g hg => by
          change p g • F (g,h) = 0
          rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]))
    simp only [Y, smul_sub]
    rw [integral_sub hFint (hpint.smul_const _), integral_smul_const, hp1, one_smul]
  refine ⟨?_, ?_⟩
  · simp only [heq]
    exact hY.integral_prod_right.norm
  simp only [heq]
  calc
    _ ≤ ∫ h, ∫ g, ‖Y (g,h)‖ ∂μ ∂μ := integral_mono hY.integral_prod_right.norm
      hY.norm.integral_prod_right (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ g, ∫ h, ‖Y (g,h)‖ ∂μ ∂μ := (integral_integral_swap hY.norm).symm
    _ ≤ ∫ g, p g * ε ∂μ := by
      apply integral_mono hY.norm.integral_prod_left (hpint.mul_const _)
      intro g
      change (∫ h, ‖Y (g,h)‖ ∂μ) ≤ p g * ε
      have hg : (∫ h, ‖Y (g,h)‖ ∂μ) = p g * ∫ h, ‖F (g,h) - F (1,h)‖ ∂μ := by
        simp only [Y, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp0 g), integral_const_mul]
      rw [hg]
      by_cases hg : g ∈ tsupport p
      · exact mul_le_mul_of_nonneg_left (hpU hg).2.le (hp0 g)
      · rw [image_eq_zero_of_notMem_tsupport hg, zero_mul, zero_mul]
    _ = ε := by rw [integral_mul_const, hp1, one_mul]

variable {𝕜 : Type} [RCLike 𝕜] {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [CompleteSpace A] (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [SFinite μ] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem integrable_density_smul (p : C(G, ℝ)) (hp : HasCompactSupport p) (e : A) :
    Integrable (fun t => p t • e) μ :=
  (p.continuous.integrable_of_hasCompactSupport hp).smul_const e

open Classical in
def densityElem (x : C(G, ℝ) × A) : HaarCrossedProduct α μ :=
  if hp : HasCompactSupport x.1 then
    HaarCrossedProduct.ofIntegrable (fun t => x.1 t • x.2) (integrable_density_smul μ x.1 hp x.2)
  else 0

omit [LocallyCompactSpace G] [T2Space G] in
theorem densityElem_eq {p : C(G, ℝ)} (hp : HasCompactSupport p) (e : A) :
    densityElem μ α (p, e) =
      HaarCrossedProduct.ofIntegrable (fun t => p t • e) (integrable_density_smul μ p hp e) := by
  simp only [densityElem, hp, ↓reduceDIte]

omit [LocallyCompactSpace G] [T2Space G] in
theorem norm_densityElem {U : Set G} {p : C(G, ℝ)} (hp : p ∈ densities μ U) (e : A) :
    ‖densityElem μ α (p, e)‖ = ‖e‖ := by
  obtain ⟨hp, _, hp0, hp1⟩ := hp
  rw [densityElem_eq μ α hp, HaarCrossedProduct.norm_eq]
  have hn : (∫ t, ‖HaarCrossedProduct.ofIntegrable (α := α) (fun t => p t • e)
      (integrable_density_smul μ p hp e) t‖ ∂μ) = ∫ t, p t * ‖e‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [HaarCrossedProduct.coe_ofIntegrable (α := α) (fun t => p t • e)
      (integrable_density_smul μ p hp e)] with t ht
    rw [ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp0 t)]
  rw [hn, integral_mul_const, hp1, one_mul]

def unitFilter (l : Filter A) : Filter (HaarCrossedProduct α μ) :=
  map (densityElem μ α) (densityFilter μ ×ˢ l)

instance (l : Filter A) [l.NeBot] : (unitFilter μ α l).NeBot := by
  unfold unitFilter
  infer_instance

omit [LocallyCompactSpace G] [T2Space G] in
theorem eventually_norm_unitFilter_le {l : Filter A} (hN : ∀ᶠ e in l, ‖e‖ ≤ 1) :
    ∀ᶠ x in unitFilter μ α l, ‖x‖ ≤ 1 := by
  have hd : ∀ᶠ p in densityFilter μ, p ∈ densities μ univ :=
    eventually_densityFilter μ univ_mem fun p hp => hp
  rw [unitFilter, eventually_map]
  filter_upwards [hd.prod_mk hN] with x hx
  obtain ⟨p, e⟩ := x
  rw [norm_densityElem μ α hx.1]
  exact hx.2

theorem tendsto_unitFilter {l : Filter A} (hl : l.IsApproximateUnit) (hN : ∀ᶠ e in l, ‖e‖ ≤ 1)
    (a : HaarCrossedProduct α μ) : Tendsto (fun x => x * a) (unitFilter μ α l) (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / 5
  have hη : 0 < η := by positivity
  obtain ⟨v, hvS, hvclose, hv, hvI⟩ := a.integrable.exists_hasCompactSupport_integral_sub_le hη
  let K' := tsupport v
  have hK' : IsCompact K' := hvS
  let δ := η / (μ.real K' + 1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : G)
  let F (z : G × G) : A := α z.1 (v (z.1⁻¹ * z.2))
  have hF : Continuous F := α.continuous_uncurry.comp
    (continuous_fst.prodMk (hv.comp (continuous_fst.inv.mul continuous_snd)))
  have hS : ∀ t ∈ K, ∀ g ∉ K * K', F (t, g) = 0 := by
    intro t ht g hg
    have hf0 : v (t⁻¹ * g) = 0 := image_eq_zero_of_notMem_tsupport fun hh =>
      hg ⟨t, ht, t⁻¹ * g, hh, mul_inv_cancel_left t g⟩
    simp only [F, hf0, map_zero]
  have hP := eventually_average_close μ F hF hK hKn (hK.mul hK') hS hη
  have hd : ∀ᶠ p in densityFilter μ, p ∈ densities μ univ :=
    eventually_densityFilter μ univ_mem fun p hp => hp
  have hE := hN.and (Analytic.BanachPair.eventually_uniformApproximateUnit_left hl hN
    (hK'.image hv) hδ)
  rw [unitFilter, eventually_map]
  filter_upwards [(hP.and hd).prod_mk hE] with x hx
  obtain ⟨p, e⟩ := x
  obtain ⟨⟨⟨hpI, hpclose⟩, hpd⟩, he, heK⟩ := hx
  have hp : HasCompactSupport p := hpd.1
  let b := densityElem μ α (p, e)
  have hb1 : ‖b‖ ≤ 1 := (norm_densityElem μ α hpd e).trans_le he
  let a₀ : HaarCrossedProduct α μ := HaarCrossedProduct.ofIntegrable v hvI
  have ha₀ := HaarCrossedProduct.coe_ofIntegrable (α := α) v hvI
  have hcI : Integrable (fun g => e * v g) μ := (ContinuousLinearMap.mul ℝ A e).integrable_comp hvI
  let c : HaarCrossedProduct α μ := HaarCrossedProduct.ofIntegrable (fun g => e * v g) hcI
  have hc := HaarCrossedProduct.coe_ofIntegrable (α := α) (fun g => e * v g) hcI
  have hsub {x y : HaarCrossedProduct α μ} {f g : G → A} (hx : x =ᵐ[μ] f) (hy : y =ᵐ[μ] g) :
      ‖x - y‖ = ∫ t, ‖f t - g t‖ ∂μ := by
    rw [HaarCrossedProduct.norm_eq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (show Lp A 1 μ from x) (show Lp A 1 μ from y), hx, hy]
      with t hs ht ht'
    change (x - y : HaarCrossedProduct α μ) t = x t - y t at hs
    rw [hs, ht, ht']
  have hca : ‖c - a₀‖ ≤ η := by
    rw [hsub hc ha₀]
    have hI : Integrable (K'.indicator fun _ => δ) μ := (integrableOn_const (C := δ)
      (hK'.measure_lt_top (μ := μ)).ne).integrable_indicator hK'.isClosed.measurableSet
    have hpt (g : G) : ‖e * v g - v g‖ ≤ K'.indicator (fun _ => δ) g := by
      by_cases hg : g ∈ K'
      · rw [Set.indicator_of_mem hg]
        exact (heK _ ⟨g, hg, rfl⟩).le
      · rw [Set.indicator_of_notMem hg, image_eq_zero_of_notMem_tsupport hg, mul_zero, sub_self,
          norm_zero]
    refine (integral_mono (hcI.sub hvI).norm hI hpt).trans ?_
    rw [integral_indicator hK'.isClosed.measurableSet, setIntegral_const]
    change μ.real K' * δ ≤ η
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq (by
      dsimp [δ]
      field_simp [ne_of_gt (show 0 < μ.real K' + 1 by positivity)])
  have haa : ‖a - a₀‖ ≤ η := (hsub EventuallyEq.rfl ha₀).trans_le hvclose
  have hmul : ‖b * a - b * a₀‖ ≤ η := by
    rw [← mul_sub]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb1).trans haa)
  have hbe : b =ᵐ[μ] fun t => p t • e := by
    change densityElem μ α (p, e) =ᵐ[μ] _
    rw [densityElem_eq μ α hp]
    exact HaarCrossedProduct.coe_ofIntegrable _ _
  have hconv : b * a₀ =ᵐ[μ] twistedConvolution α μ (fun t => p t • e) v :=
    (HaarCrossedProduct.coe_mul b a₀).trans (twistedConvolution_congr α μ hbe ha₀)
  have hpt (h : G) : twistedConvolution α μ (fun t => p t • e) v h - e * v h =
      e * ((∫ t, p t • F (t, h) ∂μ) - F (1, h)) := by
    have hint : Integrable (fun t => p t • F (t, h)) μ :=
      ((p.continuous).smul (hF.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro' hp isClosed_closure (fun g hg => by
          change p g • F (g,h) = 0
          rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]))
    have h1 : twistedConvolution α μ (fun t => p t • e) v h = e * ∫ t, p t • F (t, h) ∂μ := by
      rw [← ContinuousLinearMap.mul_apply' ℝ A e, ← (ContinuousLinearMap.mul ℝ A e).integral_comp_comm hint]
      unfold twistedConvolution convolutionKernel productKernel
      apply integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [ContinuousLinearMap.mul_apply', F, smul_mul_assoc, mul_smul_comm]
    have h2 : F (1, h) = v h := by simp only [F, inv_one, one_mul, α.one_apply]
    rw [h1, h2, mul_sub]
  have hbc : ‖b * a₀ - c‖ ≤ η := by
    rw [hsub hconv hc]
    calc (∫ t, ‖twistedConvolution α μ (fun t => p t • e) v t - e * v t‖ ∂μ)
        ≤ ∫ t, ‖(∫ s, p s • F (s, t) ∂μ) - F (1, t)‖ ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hpI
            (ae_of_all _ fun t => ?_)
          dsimp only
          rw [hpt]
          exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he)
      _ ≤ η := hpclose
  have hsum : ‖b * a - a‖ ≤ η + η + η + η := by
    calc
      _ ≤ ‖b * a - b * a₀‖ + ‖b * a₀ - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η + (‖b * a₀ - c‖ + ‖c - a‖) := add_le_add hmul (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ ≤ η + (η + (‖c - a₀‖ + ‖a₀ - a‖)) := add_le_add le_rfl
        (add_le_add hbc (norm_sub_le_norm_sub_add_norm_sub _ _ _))
      _ ≤ _ := by rw [norm_sub_rev a₀ a]; linarith
  rw [dist_eq_norm]
  exact hsum.trans_lt (by dsimp [η]; linarith)

end Bost.Corollaries
