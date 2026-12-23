module

public import Bost.LocallyCompact.HaarOpenSubgroup
public import Bost.Analytic.CosetStabilizers
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Bost.LocallyCompact.HaarCompactApproximation

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal Classical

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

variable (H : OpenSubgroup G) {μ : Measure G}

instance openSubgroupSecondCountableTopology : SecondCountableTopology H :=
  (IsEmbedding.subtypeVal : IsEmbedding ((↑) : H → G)).secondCountableTopology

local instance subgroupSecondCountableTopology (S : Subgroup G) : SecondCountableTopology S :=
  (IsEmbedding.subtypeVal : IsEmbedding ((↑) : S → G)).secondCountableTopology

omit [LocallyCompactSpace G] [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem extendSubgroupFun_congr {f k : H → A} (he : f =ᵐ[openSubgroupMeasure μ H] k) :
    extendSubgroupFun H f =ᵐ[μ] extendSubgroupFun H k := by
  have he' : extendSubgroupFun H f =ᵐ[μ.restrict (H : Set G)] extendSubgroupFun H k := by
    apply (ae_restrict_iff_subtype H.isOpen.measurableSet).mpr
    change ∀ᵐ x : H ∂openSubgroupMeasure μ H, extendSubgroupFun H f x = extendSubgroupFun H k x
    filter_upwards [he] with x hx
    exact (extendSubgroupFun_coe H f x).trans (hx.trans (extendSubgroupFun_coe H k x).symm)
  filter_upwards [(ae_restrict_iff' H.isOpen.measurableSet).mp he'] with g hg
  by_cases hm : g ∈ H
  · exact hg hm
  · rw [extendSubgroupFun_off H f hm, extendSubgroupFun_off H k hm]

variable (α : IsometricAction 𝕜 G A)

abbrev openSubgroupAction : IsometricAction 𝕜 H A := α.restrict H.toSubgroup.subtype

instance [α.StronglyContinuous] : (openSubgroupAction H α).StronglyContinuous :=
  ⟨fun a => (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a).comp continuous_subtype_val⟩

omit [LocallyCompactSpace G] [T2Space G] [IsScalarTower ℝ 𝕜 A] [IsTopologicalGroup G] [SecondCountableTopology G] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem twistedConvolution_extendSubgroupFun (f k : H → A) :
    twistedConvolution α μ (extendSubgroupFun H f) (extendSubgroupFun H k) =
      extendSubgroupFun H (twistedConvolution (openSubgroupAction H α) (openSubgroupMeasure μ H) f k) := by
  funext g
  let F (x : G) := extendSubgroupFun H f x * α x (extendSubgroupFun H k (x⁻¹ * g))
  change (∫ x, F x ∂μ) = _
  by_cases hg : g ∈ H
  · have hF : F = (H : Set G).indicator F := by
      funext x
      by_cases hx : x ∈ H
      · exact (indicator_of_mem hx F).symm
      · rw [indicator_of_notMem hx F]
        simp [F, extendSubgroupFun_off H f hx]
    rw [hF, integral_indicator H.isOpen.measurableSet, ← integral_subtype_comap H.isOpen.measurableSet]
    rw [extendSubgroupFun_coe H _ ⟨g, hg⟩]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change (extendSubgroupFun H f (x : G)) * α (x : G) (extendSubgroupFun H k ((x : G)⁻¹ * g)) =
      f x * α (x : G) (k (x⁻¹ * ⟨g, hg⟩))
    rw [extendSubgroupFun_coe, ← show ((x⁻¹ * ⟨g, hg⟩ : H) : G) = (x : G)⁻¹ * g from rfl,
      extendSubgroupFun_coe]
  · rw [extendSubgroupFun_off H _ hg, ← show (∫ _ : G, (0 : A) ∂μ) = 0 by simp]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x ∈ H
    · have hng : x⁻¹ * g ∉ H := fun h => hg <| mul_inv_cancel_left x g ▸ H.mul_mem hx h
      simp [F, extendSubgroupFun_off H k hng]
    · simp [F, extendSubgroupFun_off H f hx]

variable [IsHaarMeasure μ] [SigmaFinite μ] [α.StronglyContinuous]

abbrev subgroupCrossedProduct := HaarCrossedProduct (G := H) (openSubgroupAction H α) (openSubgroupMeasure μ H)

instance subgroupCrossedProductNormedRing : NonUnitalNormedRing (subgroupCrossedProduct H α (μ := μ)) :=
  HaarCrossedProduct.instNonUnitalNormedRing (G := H)

instance subgroupCrossedProductNormedSpace : NormedSpace 𝕜 (subgroupCrossedProduct H α (μ := μ)) :=
  HaarCrossedProduct.instNormedSpace (G := H)

instance subgroupCrossedProductCompleteSpace : CompleteSpace (subgroupCrossedProduct H α (μ := μ)) :=
  HaarCrossedProduct.instCompleteSpace (G := H)

instance subgroupCrossedProductIsScalarTower [IsScalarTower 𝕜 A A] :
    IsScalarTower 𝕜 (subgroupCrossedProduct H α (μ := μ)) (subgroupCrossedProduct H α (μ := μ)) :=
  HaarCrossedProduct.instIsScalarTower (G := H)

instance subgroupCrossedProductSMulCommClass [SMulCommClass 𝕜 A A] :
    SMulCommClass 𝕜 (subgroupCrossedProduct H α (μ := μ)) (subgroupCrossedProduct H α (μ := μ)) :=
  HaarCrossedProduct.instSMulCommClass (G := H)

def extendSubgroupClass (a : subgroupCrossedProduct H α (μ := μ)) : HaarCrossedProduct α μ :=
  HaarCrossedProduct.ofIntegrable (extendSubgroupFun H a) (integrable_extendSubgroupFun μ H a.integrable)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [NormedSpace ℝ A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [CompleteSpace A] [μ.IsHaarMeasure] in
omit [LocallyCompactSpace G] [T2Space G] [α.StronglyContinuous] [IsScalarTower ℝ 𝕜 A] [SigmaFinite μ] in
theorem extendSubgroupClass_coe (a : subgroupCrossedProduct H α (μ := μ)) :
    extendSubgroupClass H α a =ᵐ[μ] extendSubgroupFun H a := HaarCrossedProduct.coe_ofIntegrable _ _

def openSubgroupEmbedding : subgroupCrossedProduct H α (μ := μ) →ₙₐ[𝕜] HaarCrossedProduct α μ where
  toFun := extendSubgroupClass H α
  map_zero' := by
    apply HaarCrossedProduct.ext
    calc
      extendSubgroupClass H α (0 : subgroupCrossedProduct H α (μ := μ)) =ᵐ[μ]
          extendSubgroupFun H (0 : subgroupCrossedProduct H α (μ := μ)) := extendSubgroupClass_coe H α 0
      _ =ᵐ[μ] extendSubgroupFun H (0 : H → A) := extendSubgroupFun_congr H HaarCrossedProduct.coe_zero
      _ =ᵐ[μ] (0 : G → A) := ae_of_all _ fun g => by
        by_cases hg : g ∈ H <;> simp [extendSubgroupFun, hg]
      _ =ᵐ[μ] (0 : HaarCrossedProduct α μ) := HaarCrossedProduct.coe_zero.symm
  map_add' a b := by
    apply HaarCrossedProduct.ext
    calc
      extendSubgroupClass H α (a + b) =ᵐ[μ] extendSubgroupFun H (a + b : subgroupCrossedProduct H α) :=
        extendSubgroupClass_coe H α (a + b)
      _ =ᵐ[μ] extendSubgroupFun H ((a : H → A) + (b : H → A)) :=
        extendSubgroupFun_congr H (HaarCrossedProduct.coe_add a b)
      _ =ᵐ[μ] extendSubgroupFun H a + extendSubgroupFun H b := ae_of_all _ fun g => by
        by_cases hg : g ∈ H <;> simp [extendSubgroupFun, hg, Pi.add_apply]
      _ =ᵐ[μ] (extendSubgroupClass H α a + extendSubgroupClass H α b : HaarCrossedProduct α μ) :=
        ((HaarCrossedProduct.coe_add (extendSubgroupClass H α a) (extendSubgroupClass H α b)).trans
          ((extendSubgroupClass_coe H α a).add (extendSubgroupClass_coe H α b))).symm
  map_smul' c a := by
    apply HaarCrossedProduct.ext
    calc
      extendSubgroupClass H α (c • a) =ᵐ[μ] extendSubgroupFun H (c • a : subgroupCrossedProduct H α) :=
        extendSubgroupClass_coe H α (c • a)
      _ =ᵐ[μ] extendSubgroupFun H (c • (a : H → A)) := extendSubgroupFun_congr H (HaarCrossedProduct.coe_smul c a)
      _ =ᵐ[μ] c • extendSubgroupFun H a := ae_of_all _ fun g => by
        by_cases hg : g ∈ H <;> simp [extendSubgroupFun, hg]
      _ =ᵐ[μ] (c • extendSubgroupClass H α a : HaarCrossedProduct α μ) :=
        ((HaarCrossedProduct.coe_smul c (extendSubgroupClass H α a)).trans
          ((extendSubgroupClass_coe H α a).mono fun _ h => congrArg (c • ·) h)).symm
  map_mul' a b := by
    apply HaarCrossedProduct.ext
    refine (HaarCrossedProduct.coe_ofIntegrable _ _).trans ((extendSubgroupFun_congr H
      (HaarCrossedProduct.coe_mul a b)).trans ?_)
    rw [← twistedConvolution_extendSubgroupFun H α a b]
    exact ((HaarCrossedProduct.coe_mul _ _).trans (twistedConvolution_congr α μ
      (HaarCrossedProduct.coe_ofIntegrable _ _) (HaarCrossedProduct.coe_ofIntegrable _ _))).symm

omit [LocallyCompactSpace G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem openSubgroupEmbedding_coe (a : subgroupCrossedProduct H α (μ := μ)) :
    openSubgroupEmbedding H α a =ᵐ[μ] extendSubgroupFun H a :=
  extendSubgroupClass_coe H α a

omit [LocallyCompactSpace G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem openSubgroupEmbedding_norm (a : subgroupCrossedProduct H α (μ := μ)) :
    ‖openSubgroupEmbedding H α a‖ = ‖a‖ := by
  rw [HaarCrossedProduct.norm_eq (openSubgroupEmbedding H α a), HaarCrossedProduct.norm_eq a,
    integral_congr_ae ((openSubgroupEmbedding_coe H α a).mono fun _ h => congrArg norm h)]
  exact integral_norm_extendSubgroupFun μ H a

omit [LocallyCompactSpace G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem openSubgroupEmbedding_isometry : Isometry (openSubgroupEmbedding H α (μ := μ)) :=
  AddMonoidHomClass.isometry_of_norm _ (openSubgroupEmbedding_norm H α)

omit [LocallyCompactSpace G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem openSubgroupEmbedding_isClosed_range : IsClosed (range (openSubgroupEmbedding H α (μ := μ))) :=
  (openSubgroupEmbedding_isometry H α).isClosedEmbedding.isClosed_range

omit [LocallyCompactSpace G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem mem_range_openSubgroupEmbedding_iff (a : HaarCrossedProduct α μ) :
    a ∈ range (openSubgroupEmbedding H α) ↔ ∀ᵐ g ∂μ, g ∉ (H : Set G) → a g = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    filter_upwards [openSubgroupEmbedding_coe H α b] with g hg hng
    exact hg.trans (extendSubgroupFun_off H b hng)
  · intro ha
    let f : H → A := fun h => a h
    have hf : Integrable f (openSubgroupMeasure μ H) :=
      (integrableOn_iff_comap_subtypeVal H.isOpen.measurableSet).mp a.integrable.integrableOn
    refine ⟨HaarCrossedProduct.ofIntegrable f hf, HaarCrossedProduct.ext ?_⟩
    refine (openSubgroupEmbedding_coe H α _).trans ((extendSubgroupFun_congr H
      (HaarCrossedProduct.coe_ofIntegrable f hf)).trans ?_)
    filter_upwards [ha] with g hg
    by_cases hm : g ∈ H
    · exact extendSubgroupFun_coe H f ⟨g, hm⟩
    · exact (extendSubgroupFun_off H f hm).trans (hg hm).symm

omit [LocallyCompactSpace G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem range_openSubgroupEmbedding_mono {K : OpenSubgroup G}
    (h : H.toSubgroup ≤ K.toSubgroup) :
    range (openSubgroupEmbedding H α (μ := μ)) ⊆ range (openSubgroupEmbedding K α) := by
  intro a ha
  apply (mem_range_openSubgroupEmbedding_iff K α a).mpr
  filter_upwards [(mem_range_openSubgroupEmbedding_iff H α a).mp ha] with g hg hgK
  exact hg fun hgH => hgK (h hgH)

omit [LocallyCompactSpace G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem directed_range_liftGeneratedStage (U : OpenSubgroup (Analytic.ComponentQuotient G)) :
    Directed (· ⊆ ·) (fun C : TopologicalSpace.Compacts (Analytic.ComponentQuotient G) =>
      range (openSubgroupEmbedding (Analytic.liftOpenSubgroup G (Analytic.CosetGraph.generatedOpenSubgroup U C))
        α (μ := μ))) := by
  intro C D
  obtain ⟨E, hCE, hDE⟩ := Analytic.CosetGraph.directed_liftGeneratedOpenSubgroup G U C D
  exact ⟨E, range_openSubgroupEmbedding_mono _ α hCE, range_openSubgroupEmbedding_mono _ α hDE⟩

omit [LocallyCompactSpace G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem openSubgroupEmbedding_ofIntegrable (f : G → A) (hf : Integrable f μ)
    (hs : ∀ g ∉ H, f g = 0) :
    HaarCrossedProduct.ofIntegrable (α := α) f hf ∈ range (openSubgroupEmbedding H α) := by
  let k : H → A := fun h => f h
  have hk : Integrable k (openSubgroupMeasure μ H) :=
    (integrableOn_iff_comap_subtypeVal H.isOpen.measurableSet).mp hf.integrableOn
  refine ⟨HaarCrossedProduct.ofIntegrable k hk, HaarCrossedProduct.ext ?_⟩
  refine (openSubgroupEmbedding_coe H α _).trans ((extendSubgroupFun_congr H
    (HaarCrossedProduct.coe_ofIntegrable k hk)).trans ?_)
  refine (show extendSubgroupFun H k =ᵐ[μ] f from ae_of_all _ fun g => ?_).trans
    (HaarCrossedProduct.coe_ofIntegrable (α := α) f hf).symm
  by_cases hg : g ∈ H
  · exact extendSubgroupFun_coe H k ⟨g, hg⟩
  · rw [extendSubgroupFun_off H k hg, hs g hg]

omit [LocallyCompactSpace G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem ofIntegrable_mem_liftGeneratedStage (U : OpenSubgroup (Analytic.ComponentQuotient G))
    (f : G → A) (hf : Integrable f μ) (hfc : HasCompactSupport f) :
    ∃ C : TopologicalSpace.Compacts (Analytic.ComponentQuotient G),
      HaarCrossedProduct.ofIntegrable (α := α) f hf ∈ range
        (openSubgroupEmbedding (Analytic.liftOpenSubgroup G (Analytic.CosetGraph.generatedOpenSubgroup U C)) α) := by
  obtain ⟨C, hC⟩ := Analytic.CosetGraph.compact_subset_liftGeneratedOpenSubgroup G U hfc
  refine ⟨C, openSubgroupEmbedding_ofIntegrable _ α f hf fun g hg => ?_⟩
  exact image_eq_zero_of_notMem_tsupport (fun h => hg (hC h))

omit [IsScalarTower ℝ 𝕜 A] in
theorem dense_iUnion_liftGeneratedStage (U : OpenSubgroup (Analytic.ComponentQuotient G)) :
    Dense (⋃ C : TopologicalSpace.Compacts (Analytic.ComponentQuotient G),
      range (openSubgroupEmbedding (Analytic.liftOpenSubgroup G (Analytic.CosetGraph.generatedOpenSubgroup U C))
        α (μ := μ))) := by
  apply (dense_compactlySupportedHaar (α := α) (μ := μ)).mono
  rintro _ ⟨f, hf, hK, rfl⟩
  exact mem_iUnion.mpr (ofIntegrable_mem_liftGeneratedStage α U f hf hK)

end Bost.LocallyCompact
