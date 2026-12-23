module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped Pointwise ENNReal NNReal

namespace Bost.LocallyCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]

def neighborhoodPowerDensity (U : Set G) (r : ℝ≥0∞) (x : G) : ℝ≥0∞ :=
  ∑' n : ℕ, r^n * (U^(n+1)).indicator (fun _ => 1) x

omit [MeasurableSpace G] [BorelSpace G] in
private theorem isOpen_neighborhoodPow {U : Set G} (hU : IsOpen U) (n : ℕ) :
    IsOpen (U^(n+1)) := by rw [pow_succ]; exact hU.mul_left

theorem measurable_neighborhoodPowerDensity {U : Set G} (hU : IsOpen U) (r : ℝ≥0∞) :
    Measurable (neighborhoodPowerDensity U r) :=
  Measurable.tsum fun n => measurable_const.mul
    (measurable_const.indicator (isOpen_neighborhoodPow hU n).measurableSet)

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem neighborhoodPowerDensity_translate (U : Set G) (r : ℝ≥0∞) {g : G} (hg : g ∈ U) (x : G) :
    r * neighborhoodPowerDensity U r (g⁻¹*x) ≤ neighborhoodPowerDensity U r x := by
  unfold neighborhoodPowerDensity
  rw [← ENNReal.tsum_mul_left]
  let f (n : ℕ) := r^n * (U^(n+1)).indicator (fun _ => 1) x
  calc
    _ ≤ ∑' n : ℕ, f (n+1) := by
      refine ENNReal.tsum_le_tsum (f := fun n : ℕ => r*(r^n*(U^(n+1)).indicator (fun _ => 1) (g⁻¹*x)))
        (g := fun n : ℕ => f (n+1)) ?_
      intro n
      by_cases hx : g⁻¹*x ∈ U^(n+1)
      · have hmem : x ∈ U^(n+1+1) := by
          rw [pow_succ']
          exact ⟨g,hg,g⁻¹*x,hx,by simp [← mul_assoc]⟩
        change r*(r^n*(U^(n+1)).indicator (fun _ => 1) (g⁻¹*x)) ≤
          r^(n+1)*(U^(n+1+1)).indicator (fun _ => 1) x
        rw [indicator_of_mem hx,indicator_of_mem hmem]
        simp only [mul_one,pow_succ',le_rfl]
      · simp [indicator_of_notMem hx]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective f

omit [MeasurableSpace G] [BorelSpace G] in
private theorem exists_neighborhood_square_cover {U : Set G} (hU : IsOpen U) (h₁ : (1 : G) ∈ U)
    (hK : IsCompact (closure U)) :
    ∃ F : Finset G, U^2 ⊆ ⋃ a ∈ F, (fun x => a⁻¹*x) ⁻¹' U := by
  let V (a : G) := (fun x => a⁻¹*x) ⁻¹' U
  have hV (a : G) : IsOpen (V a) := hU.preimage (continuous_const.mul continuous_id)
  have hCover : closure U * closure U ⊆ ⋃ a, V a := by
    intro x hx
    exact mem_iUnion.mpr ⟨x,by change x⁻¹*x ∈ U; simpa only [inv_mul_cancel] using h₁⟩
  obtain ⟨F,hF⟩ := (hK.mul hK).elim_finite_subcover V hV hCover
  have hSub : U^2 ⊆ closure U * closure U := by rw [pow_two]; exact Set.mul_subset_mul subset_closure subset_closure
  exact ⟨F,hSub.trans hF⟩

private theorem measure_power_neighborhood_le (μ : Measure G) [IsMulLeftInvariant μ] {U : Set G}
    (F : Finset G) (hF : U^2 ⊆ ⋃ a ∈ F, (fun x => a⁻¹*x) ⁻¹' U) (n : ℕ) :
    μ (U^(n+1)) ≤ (F.card : ℝ≥0∞)^n*μ U := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hCover : U^(n+1+1) ⊆ ⋃ a ∈ F, (fun x => a⁻¹*x) ⁻¹' U^(n+1) := by
      rw [show n+1+1 = 2+n by omega,pow_add]
      rintro _ ⟨x,hx,y,hy,rfl⟩
      obtain ⟨a,ha,hax⟩ := mem_iUnion₂.mp (hF hx)
      refine mem_iUnion₂.mpr ⟨a,ha,?_⟩
      change a⁻¹*(x*y) ∈ U^(n+1)
      rw [pow_succ',← mul_assoc]
      exact ⟨a⁻¹*x,hax,y,hy,rfl⟩
    calc
      _ ≤ μ (⋃ a ∈ F, (fun x => a⁻¹*x) ⁻¹' U^(n+1)) := measure_mono hCover
      _ ≤ ∑ a ∈ F, μ ((fun x => a⁻¹*x) ⁻¹' U^(n+1)) := measure_biUnion_finset_le _ _
      _ = (F.card : ℝ≥0∞)*μ (U^(n+1)) := by simp [measure_preimage_mul,nsmul_eq_mul]
      _ ≤ (F.card : ℝ≥0∞)*((F.card : ℝ≥0∞)^n*μ U) := mul_le_mul_of_nonneg_left ih zero_le
      _ = _ := by rw [pow_succ',mul_assoc]

theorem exists_neighborhoodPowerDensity (μ : Measure G) [IsHaarMeasure μ]
    {U : Set G} (hU : IsOpen U) (h₁ : (1 : G) ∈ U) (hK : IsCompact (closure U)) :
    ∃ r : ℝ≥0∞, 0 < r ∧ r < 1 ∧
      0 < ∫⁻ x, neighborhoodPowerDensity U r x ∂μ ∧ (∫⁻ x, neighborhoodPowerDensity U r x ∂μ) < ∞ := by
  obtain ⟨F,hF⟩ := exists_neighborhood_square_cover hU h₁ hK
  let z : ℝ≥0 := (F.card : ℝ≥0)+2
  let r : ℝ≥0∞ := ((z⁻¹ : ℝ≥0) : ℝ≥0∞)
  have hz : 0 < z := by unfold z; positivity
  have hr₀ : 0 < r := by unfold r; exact_mod_cast inv_pos.mpr hz
  have hz₁ : 1 < z := (show (1 : ℝ≥0) < 2 by norm_num).trans_le (le_add_of_nonneg_left zero_le)
  have hr₁ : r < 1 := ENNReal.coe_lt_coe.mpr (inv_lt_one_of_one_lt₀ hz₁)
  have hR : r*(F.card : ℝ≥0∞) < 1 := by
    change (↑z⁻¹ : ℝ≥0∞)*↑(F.card : ℝ≥0) < 1
    rw [← ENNReal.coe_mul,← ENNReal.coe_one,ENNReal.coe_lt_coe]
    calc
      _ < z⁻¹*z := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by norm_num)) (inv_pos.mpr hz)
      _ = _ := inv_mul_cancel₀ hz.ne'
  have hμ : μ U < ∞ := (measure_mono subset_closure).trans_lt hK.measure_lt_top
  have hμ₀ : 0 < μ U := hU.measure_pos (μ := μ) ⟨1,h₁⟩
  let f (n : ℕ) (x : G) := r^n*(U^(n+1)).indicator (fun _ => 1) x
  have hf (n : ℕ) : Measurable (f n) := measurable_const.mul
    (measurable_const.indicator (isOpen_neighborhoodPow hU n).measurableSet)
  have hIntegral (n : ℕ) : (∫⁻ x, f n x ∂μ) = r^n*μ (U^(n+1)) := by
    rw [lintegral_const_mul _ (measurable_const.indicator (isOpen_neighborhoodPow hU n).measurableSet),
      lintegral_indicator_const (isOpen_neighborhoodPow hU n).measurableSet,one_mul]
  refine ⟨r,hr₀,hr₁,?_,?_⟩
  · calc
      0 < μ U := hμ₀
      _ = ∫⁻ x, f 0 x ∂μ := by rw [hIntegral]; simp
      _ ≤ ∫⁻ x, neighborhoodPowerDensity U r x ∂μ := by
        exact lintegral_mono fun x => ENNReal.le_tsum (f := fun n => f n x) 0
  · change (∫⁻ x, ∑' n, f n x ∂μ) < ∞
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    calc
      _ = ∑' n : ℕ, r^n*μ (U^(n+1)) := tsum_congr hIntegral
      _ ≤ ∑' n : ℕ, (r*(F.card : ℝ≥0∞))^n*μ U := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [mul_pow,mul_assoc]
        exact mul_le_mul_of_nonneg_left (measure_power_neighborhood_le μ F hF n) zero_le
      _ < ∞ := by
        rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric]
        exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hR).ne').lt_top hμ

structure HaarModerateWeight (μ : Measure G) (K : Set G) where
  weight : G → ℝ
  integrable : Integrable weight μ
  nonneg (x : G) : 0 ≤ weight x
  mass : ∫ x, weight x ∂μ = 1
  factor : ℝ
  factor_one_le : 1 ≤ factor
  translated (g : G) (hg : g ∈ K) (x : G) : weight (g⁻¹*x) ≤ factor*weight x
  translatedInv (g : G) (hg : g ∈ K) (x : G) : weight (g*x) ≤ factor*weight x

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem neighborhoodPowerDensity_lt_top (U : Set G) {r : ℝ≥0∞} (hr : r < 1) (x : G) :
    neighborhoodPowerDensity U r x < ∞ := by
  calc
    _ ≤ ∑' n : ℕ, r^n := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hInd : (U^(n+1)).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ 1 := by
        by_cases hx : x ∈ U^(n+1) <;> simp [Set.indicator, hx]
      exact (mul_le_mul_of_nonneg_left hInd zero_le).trans_eq (mul_one _)
    _ < ∞ := by
      rw [ENNReal.tsum_geometric]
      exact (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hr).ne').lt_top

variable [LocallyCompactSpace G] [T2Space G]

omit [T2Space G] in
theorem exists_haarModerateWeight (μ : Measure G) [IsHaarMeasure μ] {K : Set G} (hK : IsCompact K) :
    Nonempty (HaarModerateWeight μ K) := by
  let A : Set G := K ∪ (Inv.inv '' K) ∪ {1}
  have hA : IsCompact A := (hK.union (hK.image continuous_inv)).union isCompact_singleton
  obtain ⟨U,hU,hAU,hUcompact⟩ := exists_isOpen_superset_and_isCompact_closure hA
  have h₁ : (1 : G) ∈ U := hAU (by simp [A])
  obtain ⟨r,hr,hr₁,hMass₀,hMassTop⟩ := exists_neighborhoodPowerDensity μ hU h₁ hUcompact
  let v (x : G) := neighborhoodPowerDensity U r x
  let w (x : G) := (v x).toReal
  have hv : Measurable v := measurable_neighborhoodPowerDensity hU r
  have hvTop (x : G) : v x < ∞ := neighborhoodPowerDensity_lt_top U hr₁ x
  have hInt : Integrable w μ := integrable_toReal_of_lintegral_ne_top hv.aemeasurable hMassTop.ne
  let m := ∫ x, w x ∂μ
  have hm : 0 < m := by
    change 0 < ∫ x, (v x).toReal ∂μ
    rw [integral_toReal hv.aemeasurable (ae_of_all _ hvTop)]
    exact ENNReal.toReal_pos hMass₀.ne' hMassTop.ne
  have hr' : 0 < r.toReal := ENNReal.toReal_pos hr.ne' (hr₁.trans ENNReal.one_lt_top).ne
  have hReal : r.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hr₁.le
  have hDom (g : G) (hg : g ∈ U) (x : G) : w (g⁻¹*x) ≤ r.toReal⁻¹*w x := by
    have h := ENNReal.toReal_mono (hvTop x).ne (neighborhoodPowerDensity_translate U r hg x)
    rw [ENNReal.toReal_mul] at h
    calc
      _ = r.toReal⁻¹*(r.toReal*w (g⁻¹*x)) := by rw [← mul_assoc,inv_mul_cancel₀ hr'.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr'.le)
  have hNormDom (g : G) (hg : g ∈ U) (x : G) : m⁻¹*w (g⁻¹*x) ≤ r.toReal⁻¹*(m⁻¹*w x) := by
    calc
      _ ≤ m⁻¹*(r.toReal⁻¹*w x) := mul_le_mul_of_nonneg_left (hDom g hg x) (inv_nonneg.mpr hm.le)
      _ = _ := by ring
  refine ⟨⟨fun x => m⁻¹*w x,hInt.const_mul _,fun x => mul_nonneg (inv_nonneg.mpr hm.le) ENNReal.toReal_nonneg,
    ?_,r.toReal⁻¹,(one_le_inv₀ hr').mpr hReal,?_,?_⟩⟩
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  · intro g hg x
    exact hNormDom g (hAU (mem_union_left _ (mem_union_left _ hg))) x
  · intro g hg x
    have hg' : g⁻¹ ∈ U := hAU (mem_union_left _ (mem_union_right _ ⟨g,hg,rfl⟩))
    simpa only [inv_inv] using hNormDom g⁻¹ hg' x

end Bost.LocallyCompact
