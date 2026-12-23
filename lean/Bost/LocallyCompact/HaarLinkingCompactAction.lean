module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarLinkingRankOne
public import Bost.LocallyCompact.HaarLinkingCorners
public import Bost.LocallyCompact.EquivariantLinkingCompactCorner
public import Bost.LocallyCompact.HaarCompactDensity
public import Bost.Analytic.CornerKasparovCycle

@[expose] public section

noncomputable section
open Filter Set Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact


variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


local notation "V" => E.hilbert.V
local notation "D" => E.linkingModule
local notation "K" => E.linkingModule.CompactEndomorphismAlgebra
local notation "J" => E.CompactEndomorphismAlgebra
local notation "Y" => E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "λ₀" => E.linkingModule.compactAction
local notation "ι" => E.linkingModule.compactEndomorphismsInclusion
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "ρ₀" => NonUnitalStarAlgHom.comp (ρ) (ι)
local notation "ρ₀ₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ₀)
local notation "hρ₀" => NonUnitalStarAlgHom.norm_apply_le (ρ₀)
local notation "P₀" => haarRegularCovariant λ₀ μ (ρ₀ₙ) (hρ₀)
local notation "H₀" => HaarL2 (H := faithfulCoefficientHilbert Y) μ

def haarReducedLinkingRankOneSpan : Submodule ℂ (H₀ →L[ℂ] H₀) :=
  (Submodule.span ℂ (range fun u : Lp V 1 μ × Lp V 1 μ =>
    (P₀).integratedHaarAlgHom μ (E.haarLinkingCoefficients μ u.1) *
      star ((P₀).integratedHaarAlgHom μ (E.haarLinkingCoefficients μ u.2)))).topologicalClosure

omit [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V] in
omit [μ.InnerRegular] in
theorem isClosed_haarReducedLinkingRankOneSpan : IsClosed (E.haarReducedLinkingRankOneSpan μ : Set (H₀ →L[ℂ] H₀)) :=
  Submodule.isClosed_topologicalClosure _

def compactUpperCoefficientCLM : J →L[ℂ] K :=
  ({ toFun := E.compactUpperCornerHom
     map_add' := map_add E.compactUpperCornerHom
     map_smul' := map_smul E.compactUpperCornerHom } : J →ₗ[ℂ] K).mkContinuous 1
    (fun x => (NonUnitalStarAlgHom.norm_apply_le E.compactUpperCornerHom x).trans_eq (one_mul _).symm)

private def rankOneCompactVector (x y : V) : J :=
  E.mkCompactEndomorphism (E.hilbert.adjointableRankOne x y) (E.hilbert.rankOne_mem_compact x y)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous]
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V] in
omit [TopologicalSpace G] in
private theorem compactUpperCoefficientCLM_rankOne (x y : V) :
    E.compactUpperCoefficientCLM (E.rankOneCompactVector x y) =
      E.linkingCreationCompact x * star (E.linkingCreationCompact y) :=
  E.compactUpperCornerHom_rankOne x y

private def compactEndomorphismIsometry : J →ₗᵢ[ℂ] E.hilbert.adjointable where
  toLinearMap := { toFun := E.compactEndomorphism, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  norm_map' _ := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [PartialOrder B] [StarOrderedRing B]
    [β.PreservesStar] [β.StronglyContinuous] [E.StronglyContinuous] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ ℂ E.hilbert.V] in
private theorem dense_span_rankOneCompact :
    Dense (Submodule.span ℂ (range fun p : V × V => E.rankOneCompactVector p.1 p.2) : Set J) := by
  intro T
  let I₀ := E.compactEndomorphismIsometry
  rw [I₀.isometry.isEmbedding.closure_eq_preimage_closure_image]
  change I₀ T ∈ closure (I₀.toLinearMap '' (Submodule.span ℂ
    (range fun p : V × V => E.rankOneCompactVector p.1 p.2) : Set J))
  rw [← Submodule.map_coe,Submodule.map_span,← range_comp]
  exact (E.hilbert.mem_closure_adjointableRankOne (E.compactEndomorphism T)).mpr (E.compactEndomorphism_mem T)

def linkingIntegratedCLM : Lp K 1 μ →L[ℂ] (H₀ →L[ℂ] H₀) :=
  (P₀).integratedHaar μ

def liftComplexL1 {X V₁ W₁ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
    (ν : Measure X) (T : V₁ →L[ℂ] W₁) : Lp V₁ 1 ν →L[ℂ] Lp W₁ 1 ν :=
  T.compLpL 1 ν

def compactUpperL1 : Lp J 1 μ →L[ℂ] Lp K 1 μ :=
  liftComplexL1 μ E.compactUpperCoefficientCLM

def haarCompactUpperIntegratedCLM : Lp J 1 μ →L[ℂ] (H₀ →L[ℂ] H₀) :=
  (E.linkingIntegratedCLM μ).comp (E.compactUpperL1 μ)

private theorem scaledRankOne_linkingIntegrated_mem (x y : V) {f : G → ℝ} (hf : Continuous f) (hK : HasCompactSupport f) :
    E.linkingIntegratedCLM μ (show Lp K 1 μ from E.realScaledCoefficient μ f hf hK
      (E.linkingCreationCompact x * star (E.linkingCreationCompact y))) ∈
      E.haarReducedLinkingRankOneSpan μ := by
  let Q := E.haarReducedLinkingRankOneSpan μ
  let a := E.realScaledCoefficient μ f hf hK (E.linkingCreationCompact x * star (E.linkingCreationCompact y))
  let L := E.linkingIntegratedCLM μ
  let L₀ : HaarCrossedProduct λ₀ μ → (H₀ →L[ℂ] H₀) := fun b => L b
  have hclosed : IsClosed (L₀ ⁻¹' (Q : Set (H₀ →L[ℂ] H₀))) :=
    (E.isClosed_haarReducedLinkingRankOneSpan μ).preimage L.continuous
  change a ∈ L₀ ⁻¹' (Q : Set (H₀ →L[ℂ] H₀))
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u,v,huv⟩ := E.exists_haarLinkingRankOne_close μ x y hf hK (half_pos hε)
  let b := E.haarLinkingCoefficients μ u * star (E.haarLinkingCoefficients μ v)
  refine ⟨b, ?_, ?_⟩
  · change (P₀).integratedHaarAlgHom μ b ∈ Q
    have hb : (P₀).integratedHaarAlgHom μ b =
        (P₀).integratedHaarAlgHom μ (E.haarLinkingCoefficients μ u) *
          star ((P₀).integratedHaarAlgHom μ (E.haarLinkingCoefficients μ v)) := by
      unfold b
      rw [map_mul, haarRegularIntegrated_star λ₀ μ (ρ₀ₙ) (hρ₀) (map_star (ρ₀))]
    rw [hb]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(u,v),rfl⟩)
  · rw [dist_comm,dist_eq_norm]
    exact huv.trans_lt (half_lt_self hε)

private def rankOneCLM (x y : V) : Lp ℂ 1 μ →L[ℂ] Lp J 1 μ :=
  liftComplexL1 μ (ContinuousLinearMap.toSpanSingleton ℂ (E.rankOneCompactVector x y))

private def realRankOneL1 (x y : V) (a : Lp ℝ 1 μ) : Lp J 1 μ :=
  E.rankOneCLM μ x y (Complex.ofRealCLM.compLpL 1 μ a)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [BorelSpace G] [PartialOrder B] [StarOrderedRing B] [β.PreservesStar]
    [β.StronglyContinuous] [E.StronglyContinuous] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ ℂ E.hilbert.V] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
private theorem realRankOneL1_ae (x y : V) (a : Lp ℝ 1 μ) :
    Lp.instCoeFun.coe (E.realRankOneL1 μ x y a) =ᵐ[μ]
      fun g => (a g : ℂ) • E.rankOneCompactVector x y := by
  let z := Complex.ofRealCLM.compLpL 1 μ a
  have h := (Complex.ofRealCLM.coeFn_compLpL a).fun_comp
    (ContinuousLinearMap.toSpanSingleton ℂ (E.rankOneCompactVector x y))
  exact ((ContinuousLinearMap.toSpanSingleton ℂ (E.rankOneCompactVector x y)).coeFn_compLpL z).trans h

omit [μ.InnerRegular] [SFinite μ] in
private theorem dense_continuousCompactRealL1 : Dense
    {a : Lp ℝ 1 μ | ∃ (f : G → ℝ) (hf : Integrable f μ),
      Continuous f ∧ HasCompactSupport f ∧ a = (memLp_one_iff_integrable.mpr hf).toLp f} := by
  intro a
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨f,hK,hf,hc,hi⟩ := (L1.integrable_coeFn a).exists_hasCompactSupport_integral_sub_le (half_pos hε)
  let b := (memLp_one_iff_integrable.mpr hi).toLp f
  refine ⟨b,⟨f,hi,hc,hK,rfl⟩,?_⟩
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  have h : (∫ g, ‖(a-b) g‖ ∂μ) = ∫ g, ‖a g-f g‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub a b,MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hi)] with g hg hb
    rw [hg,Pi.sub_apply,hb]
  rw [h]
  exact hf.trans_lt (half_lt_self hε)

private theorem realRankOneIntegrated_mem (x y : V) (a : Lp ℝ 1 μ) :
    E.haarCompactUpperIntegratedCLM μ (E.realRankOneL1 μ x y a) ∈ E.haarReducedLinkingRankOneSpan μ := by
  let C := E.haarCompactUpperIntegratedCLM μ
  let L := E.realRankOneL1 μ x y
  have hL : Continuous L := (E.rankOneCLM μ x y).continuous.comp (Complex.ofRealCLM.compLpL 1 μ).continuous
  have hclosed : IsClosed ((C ∘ L) ⁻¹' (E.haarReducedLinkingRankOneSpan μ : Set (H₀ →L[ℂ] H₀))) :=
    (E.isClosed_haarReducedLinkingRankOneSpan μ).preimage (C.continuous.comp hL)
  apply closure_minimal _ hclosed (dense_continuousCompactRealL1 μ a)
  rintro _ ⟨f,hfi,hf,hK,rfl⟩
  let p := (memLp_one_iff_integrable.mpr hfi).toLp f
  let R := E.realScaledCoefficient μ f hf hK (E.linkingCreationCompact x * star (E.linkingCreationCompact y))
  let T₁ := E.rankOneCompactVector x y
  have he : (show HaarCrossedProduct λ₀ μ from E.compactUpperCoefficientCLM.compLpL 1 μ (L p)) = R := by
    apply HaarCrossedProduct.ext
    have h₁ := E.compactUpperCoefficientCLM.coeFn_compLpL (L p)
    have h₂ := E.realRankOneL1_ae μ x y p
    filter_upwards [h₁,h₂,MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hfi),
      E.realScaledCoefficient_ae μ f hf hK (E.linkingCreationCompact x * star (E.linkingCreationCompact y))]
      with g hg hLg hp hRg
    change (E.compactUpperCoefficientCLM.compLpL 1 μ (L p)) g = R g
    rw [hg]
    have hLg' : (L p : G → J) g = (p g : ℂ) • T₁ := hLg
    rw [hLg',hp,hRg]
    change E.compactUpperCoefficientCLM ((f g : ℂ) • T₁) = f g •
      (E.linkingCreationCompact x * star (E.linkingCreationCompact y))
    rw [map_smul,E.compactUpperCoefficientCLM_rankOne]
    exact (RCLike.real_smul_eq_coe_smul _ _).symm
  change E.linkingIntegratedCLM μ (E.compactUpperCoefficientCLM.compLpL 1 μ (L p)) ∈ E.haarReducedLinkingRankOneSpan μ
  exact (congrArg (E.linkingIntegratedCLM μ) he).symm ▸ E.scaledRankOne_linkingIntegrated_mem μ x y hf hK

theorem haarCompactUpperIntegratedCLM_mem_rankOneSpan (f : Lp J 1 μ) :
    E.haarCompactUpperIntegratedCLM μ f ∈ E.haarReducedLinkingRankOneSpan μ := by
  let R : Set J := range fun p : V × V => E.rankOneCompactVector p.1 p.2
  apply map_L1_denseSpan_mem (ν := μ) R E.dense_span_rankOneCompact (E.haarReducedLinkingRankOneSpan μ)
    (E.isClosed_haarReducedLinkingRankOneSpan μ) (E.haarCompactUpperIntegratedCLM μ) _ f
  rintro _ ⟨⟨x,y⟩,rfl⟩ U hU hμ
  let p := indicatorConstLp 1 hU hμ (1 : ℝ)
  have h : E.realRankOneL1 μ x y p = indicatorConstLp 1 hU hμ (E.rankOneCompactVector x y) := by
    apply Lp.ext
    filter_upwards [E.realRankOneL1_ae μ x y p,
      indicatorConstLp_coeFn (p := 1) (hs := hU) (hμs := hμ) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 1) (hs := hU) (hμs := hμ) (c := E.rankOneCompactVector x y)]
      with g hg hp hq
    change Lp.instCoeFun.coe (E.realRankOneL1 μ x y p) g =
      Lp.instCoeFun.coe (indicatorConstLp 1 hU hμ (E.rankOneCompactVector x y)) g
    rw [hg,hp]
    have hq' : Lp.instCoeFun.coe (indicatorConstLp 1 hU hμ (E.rankOneCompactVector x y)) g =
        U.indicator (fun _ => E.rankOneCompactVector x y) g := hq
    rw [hq']
    by_cases hgU : g ∈ U <;> simp [hgU]
  exact h ▸ E.realRankOneIntegrated_mem μ x y p

local notation "λ₁" => E.linkingModule.normContinuousEndomorphismAction
local notation "ρₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ)
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le (ρ)
local notation "P" => haarRegularCovariant λ₁ μ (ρₙ) (hρ)
local notation "p₀" => CovariantRepresentation.representation (P) E.linkingFirstMultiplier
local notation "q₀" => CovariantRepresentation.representation (P) E.linkingSecondMultiplier
local notation "S" => E.reducedCompactLinkingAlgebra μ

def haarCompactUpperCrossedCoefficient (f : Lp J 1 μ) : HaarCrossedProduct λ₁ μ :=
  E.haarLinkingInclusion μ (show HaarCrossedProduct λ₀ μ from E.compactUpperL1 μ f)

omit [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V] in
omit [T2Space G] [LocallyCompactSpace G] [μ.InnerRegular] in
theorem haarCompactUpperCrossedCoefficient_ae (f : Lp J 1 μ) :
    (E.haarCompactUpperCrossedCoefficient μ f : G → Y) =ᵐ[μ]
      fun g => (ι) (E.compactUpperCornerHom (f g)) :=
  (E.haarLinkingInclusion_ae μ (show HaarCrossedProduct λ₀ μ from E.compactUpperL1 μ f)).trans
    ((E.compactUpperCoefficientCLM.coeFn_compLpL f).fun_comp (ι))

omit [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V] in
omit [μ.InnerRegular] in
theorem haarCompactUpperIntegratedCLM_eq_regular (f : Lp J 1 μ) :
    E.haarCompactUpperIntegratedCLM μ f = (P).integratedHaarAlgHom μ (E.haarCompactUpperCrossedCoefficient μ f) :=
  regularIntegrated_mapCoefficients μ (ι) (D).compactEndomorphismsInclusion_equivariant (ρ)
    (show HaarCrossedProduct λ₀ μ from E.compactUpperL1 μ f)

theorem exists_haarCompactUpperOperator (f : Lp J 1 μ) :
    CornerHasCompactAction (p₀) (q₀) (E.regularLinkingSecondProjection_star μ) S
      (E.isClosed_reducedCompactLinkingAlgebra μ) (E.haarCompactUpperIntegratedCLM μ f) :=
  exists_compactOperator_of_image_rankOneClosure (p₀) (q₀) (E.regularLinkingSecondProjection_star μ)
    (E.regularLinkingFirstProjection_star μ) S (E.isClosed_reducedCompactLinkingAlgebra μ)
    (E.haarCompactLinkingRectangularVector μ) (fun x => (P₀).integratedHaarAlgHom μ (E.haarLinkingCoefficients μ x))
    (E.haarCompactLinkingRectangularVector_val μ) (E.haarCompactUpperIntegratedCLM_mem_rankOneSpan μ f)

end Bost.Analytic.EquivariantHilbertModule
