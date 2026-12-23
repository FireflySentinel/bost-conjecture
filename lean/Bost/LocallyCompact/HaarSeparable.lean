module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarFunctoriality
public import Bost.LocallyCompact.UniversalReducedComparisonK
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Topology TopologicalSpace

namespace Bost.LocallyCompact

section CompactExtension

variable {G A : Type*} [TopologicalSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup A] [SeparableSpace A]
    {K : Set G} [CompactSpace K]
    (μ : Measure G) [IsLocallyFiniteMeasure μ]

theorem compactSet_isCompact : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance

def compactSectionExtension (f : C(K, A)) : G → A :=
  Function.extend (Subtype.val : K → G) f 0

private theorem compactSectionExtension_inside (f : C(K, A)) (g : K) :
    compactSectionExtension f g.val=f g :=
  Subtype.val_injective.extend_apply _ _ g

private theorem compactSectionExtension_outside (f : C(K, A)) {g : G} (hg : g ∉ K) :
    compactSectionExtension f g=0 :=
  Function.extend_apply' _ _ _ (fun ⟨x,hx⟩ => hg (hx ▸ x.property))

theorem integrable_compactSectionExtension (f : C(K, A)) :
    Integrable (compactSectionExtension f) μ := by
  have hK : IsCompact K := compactSet_isCompact
  have hMeas : AEStronglyMeasurable (compactSectionExtension f) μ :=
    ((MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet).stronglyMeasurable_extend
      f.continuous.stronglyMeasurable stronglyMeasurable_const).aestronglyMeasurable
  have hBound : Integrable (K.indicator (fun _ => ‖f‖)) μ :=
    (integrable_indicator_iff hK.isClosed.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  refine hBound.mono' hMeas (ae_of_all _ fun g => ?_)
  by_cases hg : g ∈ K
  · rw [Set.indicator_of_mem hg,compactSectionExtension_inside (g := ⟨g,hg⟩)]
    exact f.norm_coe_le_norm ⟨g,hg⟩
  · rw [Set.indicator_of_notMem hg,compactSectionExtension_outside f hg,norm_zero]

def compactSectionL1 (f : C(K, A)) : Lp A 1 μ :=
  (memLp_one_iff_integrable.mpr (integrable_compactSectionExtension μ f)).toLp
    (compactSectionExtension f)

theorem compactSectionL1_ae (f : C(K, A)) :
    (compactSectionL1 μ f : G → A)=ᵐ[μ] compactSectionExtension f :=
  MemLp.coeFn_toLp _

theorem continuous_compactSectionL1 : Continuous (compactSectionL1 (A := A) (K := K) μ) := by
  have hK : IsCompact K := compactSet_isCompact
  apply (LipschitzWith.of_dist_le_mul (K := (μ K).toNNReal) fun f k => ?_).continuous
  rw [dist_eq_norm,dist_eq_norm,L1.norm_eq_integral_norm]
  have he : (fun g => ‖(compactSectionL1 μ f-compactSectionL1 μ k : Lp A 1 μ) g‖) =ᵐ[μ]
      fun g => ‖compactSectionExtension f g-compactSectionExtension k g‖ := by
    filter_upwards [Lp.coeFn_sub (compactSectionL1 μ f) (compactSectionL1 μ k),
      compactSectionL1_ae μ f,compactSectionL1_ae μ k] with g h hf hk
    exact congrArg norm (h.trans (congrArg₂ (· - ·) hf hk))
  rw [integral_congr_ae he]
  let u : G → ℝ := K.indicator (fun _ => ‖f-k‖)
  have hu : Integrable u μ :=
    (integrable_indicator_iff hK.isClosed.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  calc
    _ ≤ ∫ g, u g ∂μ := by
      refine integral_mono (Integrable.norm ((integrable_compactSectionExtension μ f).sub
        (integrable_compactSectionExtension μ k))) hu (fun g => ?_)
      by_cases hg : g ∈ K
      · change ‖compactSectionExtension f g-compactSectionExtension k g‖ ≤ K.indicator (fun _ => ‖f-k‖) g
        rw [Set.indicator_of_mem hg,compactSectionExtension_inside (g := ⟨g,hg⟩),
          compactSectionExtension_inside (g := ⟨g,hg⟩)]
        exact (f-k).norm_coe_le_norm ⟨g,hg⟩
      · change ‖compactSectionExtension f g-compactSectionExtension k g‖ ≤ K.indicator (fun _ => ‖f-k‖) g
        rw [Set.indicator_of_notMem hg,compactSectionExtension_outside f hg,
          compactSectionExtension_outside k hg,sub_zero,norm_zero]
    _ = _ := by
      dsimp only [u]
      rw [integral_indicator_const _ hK.isClosed.measurableSet]
      rfl

end CompactExtension

theorem separable_haarL1 {G A : Type*} [TopologicalSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [SeparableSpace A]
    (μ : Measure G) [IsLocallyFiniteMeasure μ] [μ.Regular] : SeparableSpace (Lp A 1 μ) := by
  let K := CompactExhaustion.choice G
  have hKc (n : ℕ) : CompactSpace (K n) := isCompact_iff_compactSpace.mp (K.isCompact n)
  let U : Set (Lp A 1 μ) := ⋃ n, Set.range (compactSectionL1 (A := A) (K := K n) μ)
  have hSep : IsSeparable U := IsSeparable.iUnion fun n => by
    have : CompactSpace (K n) := isCompact_iff_compactSpace.mp (K.isCompact n)
    exact isSeparable_range (continuous_compactSectionL1 (A := A) (K := K n) μ)
  have hDense : Dense U := by
    intro x
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨g,hg,hApprox,hCont,hInt⟩ :=
      (L1.integrable_coeFn x).exists_hasCompactSupport_integral_sub_le (half_pos hε)
    obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact hg
    let f : C(K n, A) := ⟨fun t => g t.val,hCont.comp continuous_subtype_val⟩
    let y := compactSectionL1 μ f
    have hExtension : compactSectionExtension f=g := by
      funext t
      by_cases ht : t ∈ K n
      · exact compactSectionExtension_inside f ⟨t,ht⟩
      · rw [compactSectionExtension_outside f ht]
        by_contra! hne
        exact ht (hn (subset_tsupport _ (Function.mem_support.mpr hne.symm)))
    refine ⟨y,Set.mem_iUnion.mpr ⟨n,⟨f,rfl⟩⟩,?_⟩
    rw [dist_eq_norm,L1.norm_eq_integral_norm]
    have he : (fun t => ‖(x-y : Lp A 1 μ) t‖) =ᵐ[μ] fun t => ‖x t-g t‖ := by
      filter_upwards [Lp.coeFn_sub x y,compactSectionL1_ae μ f] with t hxy hy
      rw [hExtension] at hy
      exact congrArg norm (hxy.trans (congrArg (x t - ·) hy))
    rw [integral_congr_ae he]
    exact hApprox.trans_lt (half_lt_self hε)
  exact hDense.isSeparable_iff.mp hSep

theorem separable_universalReducedHaar {G B : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B] [SeparableSpace B]
    (β : IsometricAction ℂ G B) [β.PreservesStar] [β.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] :
    SeparableSpace ↥(UniversalReducedHaarCrossedProduct β μ) := by
  let : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ
  let : SeparableSpace (HaarCrossedProduct β μ) := separable_haarL1 (A := B) μ
  exact (denseRange_universalRegularHaarComparison β μ).separableSpace
    (continuous_universalRegularHaarComparison β μ)

end Bost.LocallyCompact
