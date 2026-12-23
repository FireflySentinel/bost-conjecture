module

public import Bost.LocallyCompact.CompactInducedHaarSupport
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

noncomputable section
open Filter Set Topology MeasureTheory MeasureTheory.Measure Bost.Analytic ZeroAtInftyContinuousMap
open scoped Pointwise ZeroAtInfty

namespace Bost.LocallyCompact

set_option backward.isDefEq.respectTransparency false

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [StarRing A] [CStarRing A] [StarModule ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    {K : Subgroup G} (β : IsometricAction 𝕜 K A) [β.PreservesStar]
    [T2Space (G ⧸ K)] [LocallyCompactSpace (G ⧸ K)]

local notation "D" => CompactInducedCoefficients β
local notation "π" => (QuotientGroup.mk : G → G ⧸ K)
local notation "α" => compactInducedCoefficientAction β

omit [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [StarModule ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
omit [CompleteSpace A] in
theorem exists_compactInducedBaseScalar_close_uniform (hK : IsCompact (K : Set G))
    {S : Set D} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : C₀(G ⧸ K, ℝ), HasCompactSupport φ ∧ (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧
      ∀ a ∈ S, ‖a - compactInducedBaseScalar β φ a‖ ≤ ε := by
  obtain ⟨B, _, hB, hcover⟩ := hS.finite_cover_balls (half_pos hε)
  have htail (b : B) : ∃ C : Set (G ⧸ K), IsCompact C ∧
      ∀ y ∉ C, compactInducedNormSection β hK b.val y < ε / 2 := by
    let n := compactInducedNormSection β hK b.val
    obtain ⟨C, hC, ht⟩ := hasBasis_cocompact.mem_iff.mp
      (Metric.tendsto_nhds.mp (zero_at_infty n) (ε / 2) (half_pos hε))
    refine ⟨C, hC, fun y hy => (le_abs_self _).trans_lt ?_⟩
    have h := ht hy
    change dist (n y) 0 < ε / 2 at h
    simpa only [Real.dist_eq, sub_zero] using h
  choose C hC htail' using htail
  let : Finite B := hB.to_subtype
  let E := ⋃ b : B, C b
  have hE : IsCompact E := isCompact_iUnion hC
  obtain ⟨v, hv, _, hvc, hvr⟩ := exists_continuous_one_zero_of_isCompact hE isClosed_empty (disjoint_empty E)
  let φ : C₀(G ⧸ K, ℝ) := ⟨v, hvc.is_zero_at_infty⟩
  refine ⟨φ, hvc, hvr, fun a ha => ?_⟩
  change ‖(a - compactInducedBaseScalar β φ a).val.toBCF‖ ≤ ε
  apply (BoundedContinuousFunction.norm_le hε.le).mpr
  intro x
  let y := π x
  change ‖a.val x - v y • a.val x‖ ≤ ε
  by_cases hy : y ∈ E
  · rw [show v y = (1 : ℝ) from hv hy, one_smul, sub_self, norm_zero]
    exact hε.le
  · obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp (hcover ha)
    let b' : B := ⟨b, hb⟩
    have hy' : y ∉ C b' := fun h => hy (mem_iUnion.mpr ⟨b', h⟩)
    have hbval : ‖b.val x‖ < ε / 2 := htail' b' y hy'
    rw [Metric.mem_ball, dist_eq_norm] at hab
    have hdiff : ‖a.val x - b.val x‖ < ε / 2 := (show ‖(a - b).val x‖ ≤ ‖a - b‖ from
      (a - b).val.toBCF.norm_coe_le_norm x).trans_lt hab
    have hnorm : ‖a.val x‖ ≤ ε := calc
      _ ≤ ‖a.val x - b.val x‖ + ‖b.val x‖ := norm_le_norm_sub_add _ _
      _ ≤ ε := by linarith
    calc
      _ = ‖(1 - v y) • a.val x‖ := by rw [sub_smul, one_smul]
      _ = (1 - v y) * ‖a.val x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hvr y).2)]
      _ ≤ ‖a.val x‖ := mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hvr y).1)
      _ ≤ ε := hnorm

omit [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem exists_compactInducedHaarBiCutoff_close (hK : IsCompact (K : Set G)) (f : G → D)
    (hf : Continuous f) (hfc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ ψ : C₀(G ⧸ K, ℝ), HasCompactSupport φ ∧ HasCompactSupport ψ ∧
      ∀ g : G, ‖(f g - compactInducedHaarBiCutoff β φ ψ f g : D)‖ ≤ ε := by
  let act (z : G × D) : D := α z.1 z.2
  let pair (g : G) : G × D := (g⁻¹, f g)
  let f' : G → D := act ∘ pair
  have hα : Continuous act := (compactInducedCoefficientAction β).continuous_uncurry
  have hpair : Continuous pair := continuous_inv.prodMk hf
  have hf' : Continuous f' := Continuous.comp (f := pair) (g := act) hα hpair
  obtain ⟨φ, hφc, hφr, hφ⟩ := exists_compactInducedBaseScalar_close_uniform β hK (hfc.image hf) (half_pos hε)
  obtain ⟨ψ, hψc, _, hψ⟩ := exists_compactInducedBaseScalar_close_uniform β hK (hfc.image hf') (half_pos hε)
  have hφ₁ : ‖φ‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun y => by
    change ‖φ y‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hφr y).1]
    exact (hφr y).2
  refine ⟨φ, ψ, hφc, hψc, fun g => ?_⟩
  by_cases hg : g ∈ tsupport f
  · let a := f g
    let b := α g (compactInducedBaseScalar β ψ (f' g))
    have hb : ‖a - b‖ ≤ ε / 2 := by
      have ha : α g (f' g) = a := by
        change α g (α g⁻¹ a) = a
        rw [← (compactInducedCoefficientAction β).mul_apply, mul_inv_cancel,
          (compactInducedCoefficientAction β).one_apply]
      calc
        ‖a - b‖ = ‖α g (f' g - compactInducedBaseScalar β ψ (f' g))‖ :=
          congrArg (fun d : D => ‖d‖) (by rw [map_sub, ha])
        _ = ‖f' g - compactInducedBaseScalar β ψ (f' g)‖ := (compactInducedCoefficientAction β).norm_apply _ _
        _ ≤ _ := hψ _ ⟨g, hg, rfl⟩
    have hsub : compactInducedBaseScalar β φ a - compactInducedBaseScalar β φ b =
        compactInducedBaseScalar β φ (a - b) :=
      Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => (smul_sub _ _ _).symm)
    change ‖a - compactInducedBaseScalar β φ b‖ ≤ _
    calc
      _ ≤ ‖a - compactInducedBaseScalar β φ a‖ +
          ‖compactInducedBaseScalar β φ a - compactInducedBaseScalar β φ b‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hφ _ ⟨g, hg, rfl⟩) (by
        rw [hsub]
        exact (norm_compactInducedBaseScalar_le β φ (a - b)).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hφ₁).trans hb))
      _ = ε := by ring
  · have hzero : f g = 0 := image_eq_zero_of_notMem_tsupport hg
    have hclip : compactInducedHaarBiCutoff β φ ψ f g = 0 := by
      unfold compactInducedHaarBiCutoff
      have hφ₀ (η : C₀(G ⧸ K, ℝ)) : compactInducedBaseScalar β η (0 : D) = 0 :=
        Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => smul_zero _)
      rw [hzero, map_zero, hφ₀, map_zero, hφ₀]
    rw [hzero, hclip, sub_self, norm_zero]
    exact hε.le

section Haar

variable [NormalSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [inducedRealSpace : NormedSpace ℝ (CompactInducedCoefficients β)]

local instance compactInducedDensityRealModule : Module ℝ (CompactInducedCoefficients β) :=
  inducedRealSpace.toModule

variable [IsScalarTower ℝ 𝕜 (CompactInducedCoefficients β)]
    [IsScalarTower ℝ (CompactInducedCoefficients β) (CompactInducedCoefficients β)]
    [SMulCommClass ℝ (CompactInducedCoefficients β) (CompactInducedCoefficients β)]

local notation "B" => HaarCrossedProduct α μ

omit [T2Space G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [StarModule ℝ A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [T2Space (G ⧸ K)] [LocallyCompactSpace (G ⧸ K)] [NormalSpace G]
    [IsScalarTower ℝ 𝕜 D] in
private theorem norm_sub_inducedHaarClass (u : B) (f : G → D) (hf : Integrable f μ) :
    ‖u - HaarCrossedProduct.ofIntegrable («α» := α) f hf‖ = ∫ g, ‖u g - f g‖ ∂μ := by
  rw [HaarCrossedProduct.norm_eq]
  let F : B := HaarCrossedProduct.ofIntegrable («α» := α) f hf
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (show Lp D 1 μ from u) (show Lp D 1 μ from F),
    HaarCrossedProduct.coe_ofIntegrable («α» := α) f hf] with g h₁ h₂
  change (u - F : B) g = u g - F g at h₁
  rw [h₁, h₂]

omit [StarModule ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℝ 𝕜 D] in
theorem dense_inducedHaarSupportedKernels (hK : IsCompact (K : Set G)) :
    Dense {u : B | ∃ (f : G → D) (hf : Integrable f μ) (L R : Set (G ⧸ K)),
      Continuous f ∧ IsCompact L ∧ IsCompact R ∧ InducedKernelSupported β f L R ∧
        u = HaarCrossedProduct.ofIntegrable («α» := α) f hf} := by
  intro u
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨f, hfc, hfε, hf, hfi⟩ := u.integrable.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  let E := tsupport f
  have hE : IsCompact E := hfc
  let δ := (ε / 4) / (μ.real E + 1)
  have hδ : 0 < δ := div_pos (by positivity) (by positivity)
  obtain ⟨φ, ψ, hφ, hψ, hclose⟩ := exists_compactInducedHaarBiCutoff_close β hK f hf hfc hδ
  let v := compactInducedHaarBiCutoff β φ ψ f
  have hv : Continuous v := continuous_compactInducedHaarBiCutoff β φ ψ hf
  have hs : InducedKernelSupported β v (tsupport φ) (tsupport ψ) := compactInducedHaarBiCutoff_supported β φ ψ f
  have hvc : HasCompactSupport v := hasCompactSupport_inducedKernelSupported β hK hs hφ hψ
  have hvi : Integrable v μ := hv.integrable_of_hasCompactSupport hvc
  have hv₀ (g : G) (hg : g ∉ E) : v g = 0 := by
    apply Subtype.ext
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change φ (π x) • (ψ (π (g⁻¹ * x)) • (f g).val (g⁻¹⁻¹ * (g⁻¹ * x))) = 0
    rw [image_eq_zero_of_notMem_tsupport hg]
    simp
  have hb (g : G) : ‖f g - v g‖ ≤ E.indicator (fun _ => δ) g := by
    by_cases hg : g ∈ E
    · rw [indicator_of_mem hg]
      exact hclose g
    · rw [indicator_of_notMem hg, image_eq_zero_of_notMem_tsupport hg, hv₀ g hg, sub_self, norm_zero]
  have hbint : Integrable (E.indicator (fun _ => δ)) μ :=
    (integrable_indicator_iff hE.isClosed.measurableSet).mpr
      (integrableOn_const (C := δ) (hE.measure_lt_top (μ := μ)).ne)
  have hδE : μ.real E * δ ≤ ε / 4 := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < μ.real E + 1 by positivity)).mpr
    rw [mul_comm (μ.real E)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  let u' : B := HaarCrossedProduct.ofIntegrable («α» := α) f hfi
  let v' : B := HaarCrossedProduct.ofIntegrable («α» := α) v hvi
  have huv : ‖u' - v'‖ ≤ ε / 4 := by
    rw [norm_sub_inducedHaarClass β μ u' v hvi]
    have hfp : (u' : G → D) =ᵐ[μ] f := HaarCrossedProduct.coe_ofIntegrable («α» := α) f hfi
    have he : (∫ g, ‖u' g - v g‖ ∂μ) = ∫ g, ‖f g - v g‖ ∂μ :=
      integral_congr_ae (hfp.mono (fun g hg => congrArg (fun d : D => ‖d - v g‖) hg))
    rw [he]
    calc
      _ ≤ ∫ g, E.indicator (fun _ => δ) g ∂μ := integral_mono (hfi.sub hvi).norm hbint hb
      _ = μ.real E * δ := by rw [integral_indicator_const δ hE.isClosed.measurableSet]; rfl
      _ ≤ ε / 4 := hδE
  refine ⟨v', ⟨v, hvi, tsupport φ, tsupport ψ, hv, hφ, hψ, hs, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hu' : ‖u - u'‖ ≤ ε / 2 := (norm_sub_inducedHaarClass β μ u f hfi).trans_le hfε
  have hfin : ‖u - u'‖ + ‖u' - v'‖ < ε := by linarith
  exact (norm_sub_le_norm_sub_add_norm_sub u u' v').trans_lt hfin

end Haar

end Bost.LocallyCompact
