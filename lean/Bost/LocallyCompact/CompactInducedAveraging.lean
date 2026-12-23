module

public import Bost.Analytic.BanachApproximateSurjection
public import Bost.Analytic.CompactSetVectorApproximation
public import Bost.LocallyCompact.CompactInducedFiber
public import Bost.LocallyCompact.HaarAssociativity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

noncomputable section
open Filter Set Topology MeasureTheory MeasureTheory.Measure ZeroAtInftyContinuousMap
open scoped ZeroAtInfty Pointwise

namespace Bost.Analytic

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [FirstCountableTopology G] [SecondCountableTopology G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [CompleteSpace A]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    {K : Subgroup G} [MeasurableSpace K] [BorelSpace K]
    (β : IsometricAction 𝕜 K A) [β.PreservesStar] [β.StronglyContinuous]
    (μ : Measure K) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ]

def inducedAverageAt (f : C₀(G, A)) (x : G) : A :=
  ∫ k : K, β k (f (x * (k : G))) ∂μ

omit [FirstCountableTopology G] [SecondCountableTopology G] [StarRing A] [CStarRing A]
    [CompleteSpace A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [MeasurableSpace ↥K] [BorelSpace ↥K]
    [β.PreservesStar] in
private theorem continuous_averageIntegrand (f : C₀(G, A)) :
    Continuous (fun p : G × K => β p.2 (f (p.1 * (p.2 : G)))) :=
  β.continuous_uncurry.comp (continuous_snd.prodMk
    (f.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))))

omit [IsTopologicalGroup G] [FirstCountableTopology G] [SecondCountableTopology G] [StarRing A]
    [CStarRing A] [CompleteSpace A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [MeasurableSpace ↥K]
    [BorelSpace ↥K] [β.PreservesStar] [β.StronglyContinuous] in
private theorem norm_averageIntegrand_le (f : C₀(G, A)) (x : G) (k : K) :
    ‖β k (f (x * (k : G)))‖ ≤ ‖f‖ :=
  (β.norm_apply k _).le.trans (f.toBCF.norm_coe_le_norm _)

omit [FirstCountableTopology G] [StarRing A] [CStarRing A] [CompleteSpace A] [NormedSpace ℝ A]
    [IsScalarTower ℝ 𝕜 A] [β.PreservesStar] in
omit [μ.IsMulLeftInvariant] in
private theorem integrable_averageIntegrand (f : C₀(G, A)) (x : G) :
    Integrable (fun k : K => β k (f (x * (k : G)))) μ := by
  let : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact (integrable_const (‖f‖ : ℝ)).mono'
    (((continuous_averageIntegrand β f).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ (norm_averageIntegrand_le β f x))

omit [μ.IsMulLeftInvariant] in
omit [StarRing A] [CStarRing A] [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [β.PreservesStar] in
theorem continuous_inducedAverageAt (f : C₀(G, A)) : Continuous (inducedAverageAt β μ f) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply continuousAt_of_dominated (bound := fun _ : K => ‖f‖)
  · exact Eventually.of_forall fun y => (integrable_averageIntegrand β μ f y).1
  · exact Eventually.of_forall fun y => ae_of_all μ (norm_averageIntegrand_le β f y)
  · exact integrable_const _
  · exact ae_of_all μ fun k => ((continuous_averageIntegrand β f).comp
      (continuous_id.prodMk continuous_const)).continuousAt

omit [IsTopologicalGroup G] [FirstCountableTopology G] [SecondCountableTopology G] [StarRing A]
    [CStarRing A] [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [BorelSpace ↥K] [β.PreservesStar]
    [β.StronglyContinuous] in
omit [μ.IsMulLeftInvariant] in
private theorem norm_inducedAverageAt_le (f : C₀(G, A)) (x : G) : ‖inducedAverageAt β μ f x‖ ≤ ‖f‖ := by
  simpa [inducedAverageAt] using norm_integral_le_of_norm_le_const (ae_of_all μ (norm_averageIntegrand_le β f x))

omit [FirstCountableTopology G] [StarRing A] [CStarRing A] [β.PreservesStar] in
theorem inducedAverageAt_equivariant (f : C₀(G, A)) (x : G) (k : K) :
    inducedAverageAt β μ f (x * (k : G)) = β k⁻¹ (inducedAverageAt β μ f x) := by
  let T := (β.toContinuousLinearMap k⁻¹).restrictScalars ℝ
  calc
    _ = ∫ l : K, β (k⁻¹ * l) (f ((x * (k : G)) * ((k⁻¹ * l : K) : G))) ∂μ := by
      symm
      exact integral_mul_left_eq_self (fun l : K => β l (f (x * (k : G) * (l : G)))) k⁻¹
    _ = ∫ l : K, T (β l (f (x * (l : G)))) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro l
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left, β.mul_apply]
      rfl
    _ = _ := T.integral_comp_comm (integrable_averageIntegrand β μ f x)

omit [FirstCountableTopology G] [SecondCountableTopology G] [StarRing A] [CStarRing A]
    [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [BorelSpace ↥K] [β.PreservesStar]
    [β.StronglyContinuous] [μ.IsMulLeftInvariant] in
theorem inducedAverageAt_vanishes (hK : IsCompact (K : Set G)) (f : C₀(G, A)) :
    Tendsto (inducedAverageAt β μ f) (cocompact G) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨D, hD, htail⟩ := hasBasis_cocompact.mem_iff.mp (Metric.tendsto_nhds.mp (zero_at_infty f) (ε / 2) (half_pos hε))
  filter_upwards [(hD.mul hK.inv).compl_mem_cocompact] with x hx
  rw [dist_zero_right]
  have hb (k : K) : ‖β k (f (x * (k : G)))‖ ≤ ε / 2 := by
    have hnot : x * (k : G) ∉ D := fun h =>
      hx ⟨x * (k : G), h, (k : G)⁻¹, by simpa only [Set.mem_inv, inv_inv, SetLike.mem_coe] using k.property,
        mul_inv_cancel_right _ _⟩
    have hb' := htail hnot
    change dist (f (x * (k : G))) 0 < ε / 2 at hb'
    rw [dist_zero_right] at hb'
    exact (β.norm_apply k _).le.trans hb'.le
  have hle : ‖inducedAverageAt β μ f x‖ ≤ ε / 2 := by
    simpa [inducedAverageAt] using norm_integral_le_of_norm_le_const (ae_of_all μ hb)
  exact hle.trans_lt (half_lt_self hε)

def compactInducedAverage (hK : IsCompact (K : Set G)) (f : C₀(G, A)) : CompactInducedCoefficients β where
  val := ⟨⟨inducedAverageAt β μ f, continuous_inducedAverageAt β μ f⟩, inducedAverageAt_vanishes β μ hK f⟩
  property := inducedAverageAt_equivariant β μ f

@[simp] theorem compactInducedAverage_apply (hK : IsCompact (K : Set G)) (f : C₀(G, A)) (x : G) :
    (compactInducedAverage β μ hK f).val x = ∫ k : K, β k (f (x * (k : G))) ∂μ := rfl

theorem norm_compactInducedAverage_le (hK : IsCompact (K : Set G)) (f : C₀(G, A)) :
    ‖compactInducedAverage β μ hK f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x => norm_inducedAverageAt_le β μ f x

@[simp] theorem compactInducedAverage_eq (hK : IsCompact (K : Set G)) (f : CompactInducedCoefficients β) :
    compactInducedAverage β μ hK f.val = f := by
  apply Subtype.ext
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [compactInducedAverage_apply]
  have hf (k : K) : β k (f.val (x * (k : G))) = f.val x := by
    rw [f.property, ← β.mul_apply, mul_inv_cancel, β.one_apply]
  calc
    _ = ∫ _ : K, f.val x ∂μ := integral_congr_ae (ae_of_all μ hf)
    _ = _ := by simp

variable [T2Space G] [LocallyCompactSpace G]

include μ in
theorem exists_compactInducedFiberLift (hK : IsCompact (K : Set G)) (a : A) :
    ∃ f : CompactInducedCoefficients β, compactInducedFiberEval β f = a ∧ ‖f‖ ≤ 2 * ‖a‖ := by
  let T : CompactInducedCoefficients β →L[𝕜] A :=
    { toFun := compactInducedFiberEval β
      map_add' := map_add _
      map_smul' := map_smul _
      cont := continuous_compactInducedFiberEval β }
  change ∃ f, T f = a ∧ ‖f‖ ≤ 2 * ‖a‖
  refine exists_preimage_of_approx T (fun b => ?_) a
  by_cases hb : b = 0
  · refine ⟨0, by simp, ?_⟩
    rw [hb, map_zero, sub_zero, norm_zero, mul_zero]
  have hinv : Continuous (fun k : K => k⁻¹) :=
    (continuous_inv.comp (continuous_subtype_val : Continuous (fun k : K => (k : G)))).subtype_mk _
  let u : C(↥(K : Set G), A) := ⟨fun k => β k⁻¹ b,
    (IsometricAction.StronglyContinuous.continuous_orbit (α := β) b).comp hinv⟩
  have hbound (k : K) : ‖u k‖ ≤ ‖b‖ := (β.norm_apply k⁻¹ b).le
  obtain ⟨F, hF, hgap⟩ := exists_c0_approxExtension hK u (norm_nonneg b) hbound
    (show 0 < (1 / 2 : ℝ) * ‖b‖ from mul_pos (by norm_num) (norm_pos_iff.mpr hb))
  let f := compactInducedAverage β μ hK F
  refine ⟨f, (norm_compactInducedAverage_le β μ hK F).trans hF, ?_⟩
  have hIn : T f = ∫ k : K, β k (F k) ∂μ := by
    change compactInducedFiberEval β (compactInducedAverage β μ hK F) = _
    simp only [compactInducedFiberEval_apply, compactInducedAverage_apply, one_mul]
  have hkin (k : K) : β k (u k) = b := by
    change β k (β k⁻¹ b) = b
    rw [← β.mul_apply, mul_inv_cancel, β.one_apply]
  have hdi (k : K) : ‖β k (F k) - b‖ ≤ 1 / 2 * ‖b‖ := calc
    _ = ‖β k (F k - u k)‖ := by rw [map_sub, hkin]
    _ = ‖F k - u k‖ := β.norm_apply k _
    _ ≤ _ := hgap k
  have hi : Integrable (fun k : K => β k (F k)) μ := by
    simpa only [one_mul] using integrable_averageIntegrand β μ F 1
  rw [norm_sub_rev, hIn]
  calc
    _ = ‖∫ k : K, β k (F k) - b ∂μ‖ := by rw [integral_sub hi (integrable_const b)]; simp
    _ ≤ _ := by simpa using norm_integral_le_of_norm_le_const (ae_of_all μ hdi)

include μ in
theorem compactInducedFiberEval_surjective (hK : IsCompact (K : Set G)) :
    Function.Surjective (compactInducedFiberEval β) := fun a => by
  obtain ⟨f, hf, _⟩ := exists_compactInducedFiberLift β μ hK a
  exact ⟨f, hf⟩

def compactSubgroupProbabilityHaar (hK : IsCompact (K : Set G)) : Measure K :=
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)

instance compactSubgroupProbabilityHaar_isProbability (hK : IsCompact (K : Set G)) :
    IsProbabilityMeasure (compactSubgroupProbabilityHaar hK) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact ⟨haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts K))⟩

instance compactSubgroupProbabilityHaar_isMulLeftInvariant (hK : IsCompact (K : Set G)) :
    IsMulLeftInvariant (compactSubgroupProbabilityHaar hK) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  change IsMulLeftInvariant (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K))
  infer_instance

theorem compactInducedFiberEval_surjective_of_compact (hK : IsCompact (K : Set G)) :
    Function.Surjective (compactInducedFiberEval β) :=
  compactInducedFiberEval_surjective β (compactSubgroupProbabilityHaar hK) hK

end Bost.Analytic
