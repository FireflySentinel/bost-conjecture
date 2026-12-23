module

public import Bost.LocallyCompact.HaarFunctoriality
public import Bost.LocallyCompact.HaarWeightedAlgebra

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Topology
open Bost.Analytic

namespace Bost.LocallyCompact.WeightedHaarCrossedProduct

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
    [α.StronglyContinuous] [β.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    {L : ContinuousLength G}

variable (φ : A →ₙₐ[𝕜] B) (hφ : Continuous φ)

def coefficientLinearMap : A →L[𝕜] B where
  toFun := φ
  map_add' := map_add φ
  map_smul' := map_smul φ
  cont := hφ

def mapCoefficientsL : WeightedHaarCrossedProduct α μ L →L[𝕜] WeightedHaarCrossedProduct β μ L :=
  (coefficientLinearMap φ hφ).compLpL 1 μ

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
private theorem coe_mapCoefficientsL (a : WeightedHaarCrossedProduct α μ L) :
    (mapCoefficientsL φ hφ (β := β) a : G → B) =ᵐ[μ] (fun g => φ (a g)) :=
  (coefficientLinearMap φ hφ).coeFn_compLp (show Lp A 1 μ from a)

variable (he : ∀ g a, φ (α g a) = β g (φ a))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem unweight_mapCoefficientsL (a : WeightedHaarCrossedProduct α μ L) :
    toUnweighted (mapCoefficientsL φ hφ (β := β) a) = HaarCrossedProduct.mapCoefficients φ hφ he (toUnweighted a) := by
  apply HaarCrossedProduct.ext
  filter_upwards [toUnweighted_coe (mapCoefficientsL φ hφ (β := β) a), toUnweighted_coe a,
    coe_mapCoefficientsL φ hφ (β := β) a, HaarCrossedProduct.coe_mapCoefficients φ hφ he (toUnweighted a)]
    with g h₁ h₂ h₃ h₄
  calc
    _ = (L.weight g)⁻¹ • φ (a g) := by rw [h₁, unweight, h₃]
    _ = φ ((L.weight g)⁻¹ • a g) :=
      ((coefficientLinearMap φ hφ).restrictScalars ℝ).map_smul _ _ |>.symm
    _ = _ := by rw [h₄, h₂]; rfl

def mapCoefficients : WeightedHaarCrossedProduct α μ L →ₙₐ[𝕜] WeightedHaarCrossedProduct β μ L where
  __ := (mapCoefficientsL φ hφ (α := α) (β := β) (μ := μ) (L := L)).toLinearMap
  map_zero' := (mapCoefficientsL φ hφ (α := α) (β := β) (μ := μ) (L := L)).map_zero
  map_mul' a b := by
    apply toUnweighted_injective
    let F := HaarCrossedProduct.mapCoefficients (μ := μ) φ hφ he
    let W := mapCoefficientsL φ hφ (α := α) (β := β) (μ := μ) (L := L)
    let iA := unweightedAlgHom (α := α) (μ := μ) (L := L)
    let iB := unweightedAlgHom (α := β) (μ := μ) (L := L)
    change iB (W (a * b)) = iB (W a * W b)
    have hW (a : WeightedHaarCrossedProduct α μ L) : iB (W a) = F (iA a) :=
      unweight_mapCoefficientsL φ hφ he a
    calc
      _ = F (iA (a * b)) := hW _
      _ = F (iA a * iA b) := congrArg F (map_mul iA a b)
      _ = F (iA a) * F (iA b) := map_mul F _ _
      _ = iB (W a) * iB (W b) := congrArg₂ (· * ·) (hW a).symm (hW b).symm
      _ = _ := (map_mul iB (W a) (W b)).symm

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem continuous_mapCoefficients :
    Continuous (mapCoefficients φ hφ he : WeightedHaarCrossedProduct α μ L → WeightedHaarCrossedProduct β μ L) :=
  (mapCoefficientsL φ hφ).continuous

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem mapCoefficients_eq_compLpL (a : WeightedHaarCrossedProduct α μ L) :
    mapCoefficients φ hφ he a = (coefficientLinearMap φ hφ).compLpL 1 μ a := rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem coe_mapCoefficients (a : WeightedHaarCrossedProduct α μ L) :
    (mapCoefficients φ hφ he a : G → B) =ᵐ[μ] (fun g => φ (a g)) :=
  coe_mapCoefficientsL φ hφ a

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem unweight_mapCoefficients (a : WeightedHaarCrossedProduct α μ L) :
    toUnweighted (mapCoefficients φ hφ he a) = HaarCrossedProduct.mapCoefficients φ hφ he (toUnweighted a) :=
  unweight_mapCoefficientsL φ hφ he a

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem norm_mapCoefficients_le (hn : ∀ a, ‖φ a‖ ≤ ‖a‖) (a : WeightedHaarCrossedProduct α μ L) :
    ‖mapCoefficients φ hφ he a‖ ≤ ‖a‖ := by
  rw [norm_eq, norm_eq a]
  apply integral_mono_ae (integrable _).norm a.integrable.norm
  filter_upwards [coe_mapCoefficients φ hφ he a] with g hg
  change ‖mapCoefficients φ hφ he a g‖ ≤ ‖a g‖
  rw [hg]
  exact hn _

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem weightInclusion_mapCoefficients {M : ContinuousLength G} (h : ∀ g, L g ≤ M g)
    (a : WeightedHaarCrossedProduct α μ M) :
    weightInclusion h (mapCoefficients φ hφ he a) = mapCoefficients φ hφ he (weightInclusion h a) := by
  apply toUnweighted_injective
  change unweightedAlgHom (weightInclusion h (mapCoefficients φ hφ he a)) =
    unweightedAlgHom (mapCoefficients φ hφ he (weightInclusion h a))
  rw [weightInclusion_unweighted]
  change toUnweighted (mapCoefficients φ hφ he a) =
    toUnweighted (mapCoefficients φ hφ he (weightInclusion h a))
  rw [unweight_mapCoefficients, unweight_mapCoefficients]
  exact congrArg (HaarCrossedProduct.mapCoefficients φ hφ he) (weightInclusion_unweighted h a).symm

section Families

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    (f : T → A →ₙₐ[𝕜] B) (hf : Continuous fun p : T × A => f p.1 p.2)
    (hEquiv : ∀ t g a, f t (α g a) = β g (f t a)) (hNorm : ∀ t a, ‖f t a‖ ≤ ‖a‖)

def familyAt (t : T) : WeightedHaarCrossedProduct α μ L →ₙₐ[𝕜] WeightedHaarCrossedProduct β μ L :=
  mapCoefficients (f t) (hf.comp (continuous_const.prodMk continuous_id)) (hEquiv t)

include hNorm in
omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
private theorem continuous_familyAt_apply (a : WeightedHaarCrossedProduct α μ L) :
    Continuous fun t => familyAt f hf hEquiv t a := by
  rw [continuous_iff_continuousAt]
  intro t
  let D (s : T) : ℝ := ∫ g, ‖f s (a g) - f t (a g)‖ ∂μ
  have hD : ContinuousAt D t := by
    apply continuousAt_of_dominated (bound := fun g => 2 * ‖a g‖)
    · apply Eventually.of_forall
      intro s
      have hs : Continuous (f s) := hf.comp (continuous_const.prodMk continuous_id)
      have ht : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
      exact ((hs.comp_aestronglyMeasurable a.integrable.1).sub
        (ht.comp_aestronglyMeasurable a.integrable.1)).norm
    · apply Eventually.of_forall
      intro s
      apply ae_of_all
      intro g
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      linarith [norm_sub_le (f s (a g)) (f t (a g)), hNorm s (a g), hNorm t (a g)]
    · exact a.integrable.norm.const_mul 2
    · apply ae_of_all
      intro g
      exact (((hf.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm).continuousAt
  have hzero : D t = 0 := by simp [D]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear : ∀ᶠ s in 𝓝 t, D s < ε := hD.eventually_lt continuousAt_const (hzero ▸ hε)
  filter_upwards [hnear] with s hs
  rw [dist_eq_norm, norm_eq]
  have hcoe : (fun g => ‖(familyAt f hf hEquiv s a - familyAt f hf hEquiv t a : WeightedHaarCrossedProduct β μ L) g‖)
      =ᵐ[μ] (fun g => ‖f s (a g) - f t (a g)‖) := by
    filter_upwards [Lp.coeFn_sub (show Lp B 1 μ from familyAt f hf hEquiv s a)
      (show Lp B 1 μ from familyAt f hf hEquiv t a),
      coe_mapCoefficients (f s) (hf.comp (continuous_const.prodMk continuous_id)) (hEquiv s) a,
      coe_mapCoefficients (f t) (hf.comp (continuous_const.prodMk continuous_id)) (hEquiv t) a]
      with g h hg h'g
    exact congrArg norm (h.trans (congrArg₂ (· - ·) hg h'g))
  rwa [integral_congr_ae hcoe]

include hNorm in
omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem continuous_familyAt :
    Continuous fun p : T × WeightedHaarCrossedProduct α μ L => familyAt f hf hEquiv p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ : ∀ᶠ z : T × WeightedHaarCrossedProduct α μ L in 𝓝 p, dist z.2 p.2 < ε / 2 :=
    Metric.tendsto_nhds.mp continuous_snd.continuousAt _ (half_pos hε)
  have h₂ : ∀ᶠ z : T × WeightedHaarCrossedProduct α μ L in 𝓝 p,
      dist (familyAt f hf hEquiv z.1 p.2) (familyAt f hf hEquiv p.1 p.2) < ε / 2 :=
    Metric.tendsto_nhds.mp ((continuous_familyAt_apply f hf hEquiv hNorm p.2).comp continuous_fst).continuousAt
      _ (half_pos hε)
  filter_upwards [h₁, h₂] with z hz hw
  apply (dist_triangle _ (familyAt f hf hEquiv z.1 p.2) _).trans_lt
  have hle : dist (familyAt f hf hEquiv z.1 z.2) (familyAt f hf hEquiv z.1 p.2) ≤ dist z.2 p.2 := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_mapCoefficients_le _ _ _ (hNorm z.1) _
  linarith

end Families

end Bost.LocallyCompact.WeightedHaarCrossedProduct
