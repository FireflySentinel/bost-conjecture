module

public import Bost.Criterion.Haar.GreenKernelOperator
public import Bost.KK.Induction
public import Bost.LocallyCompact.HaarCompactPower
public import Bost.LocallyCompact.HaarInversion
public import Bost.LocallyCompact.HaarConvolution
public import Bost.LocallyCompact.UniversalReducedCrossedProduct
public import Bost.TopSide.Cutoff

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function Filter
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace Pointwise Topology

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [CompactSpace L]

local instance secondCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
theorem isCompact_subgroupSet : IsCompact (L : Set G) :=
  isCompact_iff_compactSpace.mpr inferInstanceAs (CompactSpace L)

include μ in
omit [InnerRegular μ] in
theorem modularCharacter_subgroup (l : L) : modularCharacter (l : G) = 1 := by
  have hc : Continuous fun k : L => modularCharacter (k : G) :=
    (continuous_modularCharacter μ).comp continuous_subtype_val
  obtain ⟨M, hM⟩ := (isCompact_range hc).bddAbove
  have h₁ (k : L) : modularCharacter (k : G) ≤ 1 := by
    by_contra h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (lt_of_not_ge h)
    have hk : modularCharacter ((k ^ n : L) : G) ≤ M := hM ⟨k ^ n, rfl⟩
    rw [SubgroupClass.coe_pow, map_pow] at hk
    exact absurd (hn.trans_le hk) (lt_irrefl _)
  refine le_antisymm (h₁ l) ?_
  have he : modularCharacter (l : G) * modularCharacter ((l⁻¹ : L) : G) = 1 := by
    rw [← map_mul, InvMemClass.coe_inv, mul_inv_cancel, map_one]
  calc
    1 = modularCharacter (l : G) * modularCharacter ((l⁻¹ : L) : G) := he.symm
    _ ≤ modularCharacter (l : G) * 1 := mul_le_mul_of_nonneg_left (h₁ l⁻¹) (zero_le)
    _ = _ := mul_one _

include μ in
omit [InnerRegular μ] in
theorem measurePreserving_mul_subgroup (l : L) : MeasurePreserving (fun x : G => x * l) μ μ := by
  refine ⟨measurable_mul_const _, ?_⟩
  rw [map_right_mul_eq_modularCharacterFun_smul μ (l : G)]
  change modularCharacter (l : G) • μ = μ
  rw [modularCharacter_subgroup μ L l, one_smul]

include μ in
omit [InnerRegular μ] in
theorem integral_mul_subgroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : G → E)
    (l : L) : ∫ x, F (x * l) ∂μ = ∫ x, F x ∂μ :=
  (measurePreserving_mul_subgroup μ L l).integral_comp
    (MeasurableEquiv.mulRight (l : G)).measurableEmbedding F

include μ in
omit [InnerRegular μ] in
theorem modularFunction_mul_subgroup (x : G) (l : L) :
    modularFunction (x * (l : G)) = modularFunction x := by
  unfold modularFunction
  have h : modularCharacter ((l : G)⁻¹) = 1 := modularCharacter_subgroup μ L l⁻¹
  rw [mul_inv_rev, map_mul, h, one_mul]

include μ in
omit [InnerRegular μ] in
theorem continuous_modularFunction_haar : Continuous (modularFunction (G := G)) :=
  NNReal.continuous_coe.comp ((continuous_modularCharacter μ).comp continuous_inv)

theorem integral_eq_integral_modular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : G → E) (x : G) :
    ∫ g, F g ∂μ = ∫ y, (modularCharacter y : ℝ) • F (x * y⁻¹) ∂μ := by
  have h : ∫ y, F (x * y⁻¹) ∂(μ.map fun g : G => g⁻¹) = ∫ g, F g ∂μ := by
    have hi := (MeasurableEquiv.inv G).measurableEmbedding.integral_map (μ := μ)
      (fun y => F (x * y⁻¹))
    refine hi.trans ?_
    change ∫ y, F (x * (y⁻¹)⁻¹) ∂μ = _
    simp only [inv_inv]
    exact integral_mul_left_eq_self F x
  rw [← h, map_inv_eq_withDensity_modular μ]
  exact integral_withDensity_eq_integral_smul
    (continuous_modularCharacter μ).measurable (fun y => F (x * y⁻¹))

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]

include ν in
omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem isMulRightInvariant_subgroup : IsMulRightInvariant ν :=
  compactHaarProbability_isMulRightInvariant ν

include ν in
omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem isInvInvariant_subgroup : IsInvInvariant ν :=
  compactHaarProbability_isInvInvariant ν

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem integral_subgroup_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : L → E)
    (m : L) : ∫ l, F l ∂ν = ∫ k, F (m * k⁻¹) ∂ν := by
  have := isInvInvariant_subgroup L ν
  have h : ∫ k, F (m * k⁻¹) ∂ν = ∫ k, F (m * k) ∂ν :=
    integral_inv_eq_self (fun k => F (m * k)) ν
  rw [h]
  exact (integral_mul_left_eq_self F m).symm

variable {D : Type u} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
  [β.StronglyContinuous]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : D →⋆ₙₐ[ℂ] (H →L[ℂ] H))

theorem continuous_representation : Continuous π :=
  AddMonoidHomClass.continuous_of_bound π 1 fun a =>
    (NonUnitalStarAlgHom.norm_apply_le π a).trans_eq (one_mul _).symm

def representationLinear : D →L[ℂ] (H →L[ℂ] H) where
  toFun := π
  map_add' := map_add π
  map_smul' := map_smul π
  cont := continuous_representation π

theorem representation_integral {X : Type*} [MeasurableSpace X] {ρ : Measure X} {F : X → D}
    (hF : Integrable F ρ) : π (∫ x, F x ∂ρ) = ∫ x, π (F x) ∂ρ :=
  ((representationLinear π).integral_comp_comm hF).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace L] [MeasurableSpace L]
  [BorelSpace L] [β.PreservesStar] [β.StronglyContinuous] in
theorem action_integral {X : Type*} [MeasurableSpace X] {ρ : Measure X} {F : X → D}
    (hF : Integrable F ρ) (m : L) : β m (∫ x, F x ∂ρ) = ∫ x, β m (F x) ∂ρ :=
  ((β.toContinuousLinearMap m).integral_comp_comm hF).symm

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace L] [BorelSpace L] [CompactSpace L] [IsTopologicalGroup G]
  [β.PreservesStar] in
theorem continuous_actionComp {X : Type*} [TopologicalSpace X] {f : X → L} {g : X → D}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => β (f x) (g x) :=
  β.continuous_uncurry.comp (hf.prodMk hg)

def creationKernel (ξ : C_c(G, D)) : C_c(G × L, H →L[ℂ] H) where
  toFun p := π (β p.2⁻¹ (ξ (p.1 * (p.2 : G)⁻¹)))
  continuous_toFun := (continuous_representation π).comp (continuous_actionComp L β continuous_snd.inv
    (ξ.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd).inv)))
  hasCompactSupport' := by
    refine HasCompactSupport.intro
      ((ξ.hasCompactSupport.isCompact.mul (isCompact_subgroupSet L)).prod isCompact_univ)
      fun p hp => ?_
    have h : ξ (p.1 * (p.2 : G)⁻¹) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => hp ⟨?_, mem_univ _⟩
      exact ⟨_, h, p.2, p.2.property, by simp⟩
    rw [h]
    have h₀ : β p.2⁻¹ 0 = 0 := map_zero _
    rw [h₀, map_zero]

omit [β.PreservesStar] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace L] [BorelSpace L] in
@[simp] theorem creationKernel_apply (ξ : C_c(G, D)) (p : G × L) :
    creationKernel L β π ξ p = π (β p.2⁻¹ (ξ (p.1 * (p.2 : G)⁻¹))) := rfl

def creation (ξ : C_c(G, D)) : Lp H 2 ν →L[ℂ] Lp H 2 μ :=
  kernelCLM μ ν (creationKernel L β π ξ)

def baseKernel (f : C(L, D)) : C_c(L × L, H →L[ℂ] H) where
  toFun p := π (β p.1⁻¹ (f (p.1 * p.2⁻¹)))
  continuous_toFun := (continuous_representation π).comp (continuous_actionComp L β continuous_fst.inv
    (f.continuous.comp (continuous_fst.mul continuous_snd.inv)))
  hasCompactSupport' := HasCompactSupport.of_compactSpace _

omit [β.PreservesStar] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace L] [BorelSpace L] in
@[simp] theorem baseKernel_apply (f : C(L, D)) (p : L × L) :
    baseKernel L β π f p = π (β p.1⁻¹ (f (p.1 * p.2⁻¹))) := rfl

abbrev baseCovariant : CovariantRepresentation β (Lp H 2 ν) :=
  haarRegularCovariant β ν π.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le π)

def baseElement (f : C(L, D)) : HaarCrossedProduct β ν :=
  HaarCrossedProduct.ofIntegrable f
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

def baseIntegrated : HaarCrossedProduct β ν →ₙₐ[ℂ] (Lp H 2 ν →L[ℂ] Lp H 2 ν) :=
  (baseCovariant L ν β π).integratedHaarAlgHom ν

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [β.PreservesStar] in
theorem integrated_baseElement (f : C(L, D)) :
    baseIntegrated L ν β π (baseElement L ν β f) = kernelCLM ν ν (baseKernel L β π f) := by
  have := isMulRightInvariant_subgroup L ν
  refine ContinuousLinearMap.ext fun h => ext_inner_left ℂ fun w => ?_
  have hf : Integrable (baseElement L ν β f : L → D) ν := HaarCrossedProduct.integrable _
  have hae : (baseElement L ν β f : L → D) =ᵐ[ν] f := HaarCrossedProduct.coe_ofIntegrable _ _
  have hp (l : L) : ⟪w, (baseCovariant L ν β π).homogeneous l (f l) h⟫_ℂ =
      ∫ m, ⟪w m, π (β m⁻¹ (f l)) (h (l⁻¹ * m))⟫_ℂ ∂ν := by
    change ⟪w, haarRegularDiagonal β ν π.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le π) (f l)
      (haarRegularShift (𝕜 := ℂ) ν l h)⟫_ℂ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [haarRegularDiagonal_ae β ν π.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le π)
      (f l) (haarRegularShift (𝕜 := ℂ) ν l h), haarRegularShift_ae (𝕜 := ℂ) ν l h] with m h₁ h₂
    rw [h₁, h₂]
    rfl
  have hint : Integrable (fun p : L × L => ⟪w p.2, π (β p.2⁻¹ (f p.1)) (h (p.1⁻¹ * p.2))⟫_ℂ)
      (ν.prod ν) := by
    have h₁ : MemLp (fun p : L × L => ‖w p.2‖) 2 (ν.prod ν) := ((Lp.memLp w).comp_snd ν).norm
    have h₂ : MemLp (fun p : L × L => ‖h (p.1⁻¹ * p.2)‖) 2 (ν.prod ν) :=
      (((Lp.memLp h).comp_snd ν).comp_measurePreserving (measurePreserving_prod_inv_mul ν ν)).norm
    have hm : AEStronglyMeasurable
        (fun p : L × L => ⟪w p.2, π (β p.2⁻¹ (f p.1)) (h (p.1⁻¹ * p.2))⟫_ℂ) (ν.prod ν) := by
      refine (Lp.aestronglyMeasurable w).comp_snd.inner ?_
      refine (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (((continuous_representation π).comp (continuous_actionComp L β continuous_snd.inv
          (f.continuous.comp continuous_fst))).aestronglyMeasurable.prodMk ?_)
      exact (((Lp.aestronglyMeasurable h).comp_snd).comp_measurePreserving
        (measurePreserving_prod_inv_mul ν ν))
    refine ((h₁.integrable_mul h₂).const_mul ‖f‖).mono' hm (ae_of_all _ fun p => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    have hb : ‖π (β p.2⁻¹ (f p.1))‖ ≤ ‖f‖ :=
      (NonUnitalStarAlgHom.norm_apply_le π _).trans
        ((β.norm_apply _ _).le.trans (f.norm_coe_le_norm _))
    change _ ≤ ‖f‖ * (‖w p.2‖ * ‖h (p.1⁻¹ * p.2)‖)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((π (β p.2⁻¹ (f p.1))).le_of_opNorm_le hb _) (norm_nonneg _)
  change ⟪w, ∫ l, (baseCovariant L ν β π).homogeneous l (baseElement L ν β f l) h ∂ν⟫_ℂ = _
  rw [← integral_inner ((baseCovariant L ν β π).integrable_homogeneous_apply ν hf h),
    inner_kernelCLM]
  calc
    _ = ∫ l, ∫ m, ⟪w m, π (β m⁻¹ (f l)) (h (l⁻¹ * m))⟫_ℂ ∂ν ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with l hl
      rw [hl, hp]
    _ = ∫ m, ∫ l, ⟪w m, π (β m⁻¹ (f l)) (h (l⁻¹ * m))⟫_ℂ ∂ν ∂ν := integral_integral_swap hint
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun m => ?_)
      change ∫ l, _ ∂ν = ∫ k, _ ∂ν
      rw [integral_subgroup_sub L ν _ m]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      have he : (m * k⁻¹)⁻¹ * m = k := by group
      change ⟪w m, π (β m⁻¹ (f (m * k⁻¹))) (h ((m * k⁻¹)⁻¹ * m))⟫_ℂ =
        ⟪w m, π (β m⁻¹ (f (m * k⁻¹))) (h k)⟫_ℂ
      rw [he]

def moduleRightValue (ξ : C_c(G, D)) (f : C(L, D)) (y : G) : D :=
  ∫ l : L, β l⁻¹ (ξ (y * (l : G)⁻¹) * f l) ∂ν

omit [β.PreservesStar] [MeasurableSpace G] [BorelSpace G] [IsHaarMeasure ν] in
theorem continuous_moduleRightValue (ξ : C_c(G, D)) (f : C(L, D)) :
    Continuous (moduleRightValue L ν β ξ f) := by
  have hc : Continuous fun p : G × L => β p.2⁻¹ (ξ (p.1 * (p.2 : G)⁻¹) * f p.2) :=
    continuous_actionComp L β continuous_snd.inv ((ξ.continuous.comp
      (continuous_fst.mul (continuous_subtype_val.comp continuous_snd).inv)).mul
      (f.continuous.comp continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun (y : G) (l : L) => β l⁻¹ (ξ (y * (l : G)⁻¹) * f l)) hc isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

def moduleRight (ξ : C_c(G, D)) (f : C(L, D)) : C_c(G, D) where
  toFun := moduleRightValue L ν β ξ f
  continuous_toFun := continuous_moduleRightValue L ν β ξ f
  hasCompactSupport' := by
    refine HasCompactSupport.intro
      (ξ.hasCompactSupport.isCompact.mul (isCompact_subgroupSet L)) fun y hy => ?_
    have h (l : L) : β l⁻¹ (ξ (y * (l : G)⁻¹) * f l) = 0 := by
      have hz : ξ (y * (l : G)⁻¹) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => hy ?_
        exact ⟨_, h, l, l.property, by simp⟩
      rw [hz, zero_mul]
      exact map_zero _
    simp only [moduleRightValue, h, integral_zero]

omit [β.PreservesStar] [μ.InnerRegular] in
theorem creation_comp_integrated (ξ : C_c(G, D)) (f : C(L, D)) :
    (creation μ L ν β π ξ).comp (baseIntegrated L ν β π (baseElement L ν β f)) =
      creation μ L ν β π (moduleRight L ν β ξ f) := by
  have := isMulRightInvariant_subgroup L ν
  rw [integrated_baseElement, creation, creation, kernelCLM_comp]
  congr 1
  ext p : 1
  change ∫ m, (π (β m⁻¹ (ξ (p.1 * (m : G)⁻¹)))).comp (π (β m⁻¹ (f (m * p.2⁻¹)))) ∂ν =
    π (β p.2⁻¹ (moduleRightValue L ν β ξ f (p.1 * (p.2 : G)⁻¹)))
  have hc : Continuous fun m : L => β m⁻¹ (ξ (p.1 * (m : G)⁻¹) * f (m * p.2⁻¹)) :=
    continuous_actionComp L β continuous_inv ((ξ.continuous.comp
      (continuous_const.mul continuous_subtype_val.inv)).mul
      (f.continuous.comp (continuous_id.mul continuous_const)))
  have hi := hc.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have he : (fun m : L => (π (β m⁻¹ (ξ (p.1 * (m : G)⁻¹)))).comp (π (β m⁻¹ (f (m * p.2⁻¹))))) =
      fun m => π (β m⁻¹ (ξ (p.1 * (m : G)⁻¹) * f (m * p.2⁻¹))) := by
    funext m
    change π _ * π _ = π _
    rw [← map_mul π, ← map_mul (β m⁻¹)]
  rw [he, ← representation_integral π hi]
  congr 1
  have hc' : Continuous fun l : L => β l⁻¹ (ξ (p.1 * (p.2 : G)⁻¹ * (l : G)⁻¹) * f l) :=
    continuous_actionComp L β continuous_inv ((ξ.continuous.comp
      (continuous_const.mul continuous_subtype_val.inv)).mul f.continuous)
  have hi' := hc'.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  rw [moduleRightValue, action_integral L β hi', ← integral_mul_right_eq_self
    (fun l : L => β p.2⁻¹ (β l⁻¹ (ξ (p.1 * (p.2 : G)⁻¹ * (l : G)⁻¹) * f l))) p.2⁻¹]
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  have h₁ : p.1 * (p.2 : G)⁻¹ * ((m * p.2⁻¹ : L) : G)⁻¹ = p.1 * (m : G)⁻¹ := by
    rw [MulMemClass.coe_mul, InvMemClass.coe_inv]
    group
  have h₂ : p.2⁻¹ * (m * p.2⁻¹)⁻¹ = m⁻¹ := by group
  change _ = β p.2⁻¹ (β (m * p.2⁻¹)⁻¹ (ξ (p.1 * (p.2 : G)⁻¹ * ((m * p.2⁻¹ : L) : G)⁻¹) *
    f (m * p.2⁻¹)))
  rw [← β.mul_apply, h₁, h₂]

def pairingValue (ξ η : C_c(G, D)) (l : L) : D :=
  ∫ x, star (ξ x) * β l (η (x * (l : G))) ∂μ

omit [CompactSpace ↥L] [β.PreservesStar] [β.StronglyContinuous] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] [IsHaarMeasure μ] [InnerRegular μ] [MeasurableSpace L] [BorelSpace L] in
theorem pairingValue_apply (ξ η : C_c(G, D)) (l : L) :
    pairingValue μ L β ξ η l = ∫ x, star (ξ x) * β l (η (x * (l : G))) ∂μ := rfl

omit [β.PreservesStar] [T2Space G] [InnerRegular μ] [MeasurableSpace L] [BorelSpace L] in
theorem continuous_pairingValue (ξ η : C_c(G, D)) : Continuous (pairingValue μ L β ξ η) := by
  have hc : Continuous fun p : L × G => star (ξ p.2) * β p.1 (η (p.2 * (p.1 : G))) :=
    (ξ.continuous.comp continuous_snd).star.mul (continuous_actionComp L β continuous_fst
      (η.continuous.comp (continuous_snd.mul (continuous_subtype_val.comp continuous_fst))))
  have h := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun (l : L) (x : G) => star (ξ x) * β l (η (x * (l : G)))) hc ξ.hasCompactSupport.isCompact
  have he : pairingValue μ L β ξ η = fun l => ∫ x in tsupport ξ,
      star (ξ x) * β l (η (x * (l : G))) ∂μ := by
    funext l
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hx, star_zero, zero_mul]
  rw [he]
  exact h

def pairing (ξ η : C_c(G, D)) : C(L, D) := ⟨pairingValue μ L β ξ η, continuous_pairingValue μ L β ξ η⟩

omit [μ.InnerRegular] in
theorem adjoint_creation_comp_creation (ξ η : C_c(G, D)) :
    (adjoint (creation μ L ν β π ξ)).comp (creation μ L ν β π η) =
      baseIntegrated L ν β π (baseElement L ν β (pairing μ L β ξ η)) := by
  rw [integrated_baseElement, creation, creation, adjoint_kernelCLM, kernelCLM_comp]
  congr 1
  ext p : 1
  change ∫ x, (star (π (β p.1⁻¹ (ξ (x * (p.1 : G)⁻¹))))).comp
      (π (β p.2⁻¹ (η (x * (p.2 : G)⁻¹)))) ∂μ =
    π (β p.1⁻¹ (pairingValue μ L β ξ η (p.1 * p.2⁻¹)))
  have hc (F : G → D) (hF : Continuous F) (hs : HasCompactSupport F) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport hs
  have hi₁ : Integrable (fun x => β p.1⁻¹ (star (ξ (x * (p.1 : G)⁻¹))) *
      β p.2⁻¹ (η (x * (p.2 : G)⁻¹))) μ := by
    refine hc _ ((continuous_actionComp L β continuous_const
      (ξ.continuous.comp (continuous_mul_const _)).star).mul (continuous_actionComp L β
      continuous_const (η.continuous.comp (continuous_mul_const _)))) ?_
    refine HasCompactSupport.intro (ξ.hasCompactSupport.isCompact.image
      (continuous_mul_const (p.1 : G))) fun x hx => ?_
    have hz : ξ (x * (p.1 : G)⁻¹) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, by simp⟩
    have h₀ : β p.1⁻¹ (0 : D) = 0 := map_zero _
    rw [hz, star_zero, h₀, zero_mul]
  have he : (fun x => (star (π (β p.1⁻¹ (ξ (x * (p.1 : G)⁻¹))))).comp
      (π (β p.2⁻¹ (η (x * (p.2 : G)⁻¹))))) =
      fun x => π (β p.1⁻¹ (star (ξ (x * (p.1 : G)⁻¹))) * β p.2⁻¹ (η (x * (p.2 : G)⁻¹))) := by
    funext x
    change star (π _) * π _ = π _
    rw [← map_star π, ← IsometricAction.PreservesStar.map_star, ← map_mul π]
  rw [he, ← representation_integral π hi₁]
  congr 1
  have hi₂ : Integrable (fun x => star (ξ x) * β (p.1 * p.2⁻¹) (η (x * ((p.1 * p.2⁻¹ : L) : G)))) μ := by
    refine hc _ (ξ.continuous.star.mul (continuous_actionComp L β continuous_const
      (η.continuous.comp (continuous_mul_const _)))) ?_
    refine HasCompactSupport.intro ξ.hasCompactSupport.isCompact fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport hx, star_zero, zero_mul]
  rw [pairingValue_apply, action_integral L β hi₂, ← integral_mul_subgroup μ L _ p.1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h₁ : x * (p.1 : G) * (p.1 : G)⁻¹ = x := by group
  have h₂ : x * (p.1 : G) * (p.2 : G)⁻¹ = x * ((p.1 * p.2⁻¹ : L) : G) := by
    rw [MulMemClass.coe_mul, InvMemClass.coe_inv, mul_assoc]
  have h₃ : p.2⁻¹ = p.1⁻¹ * (p.1 * p.2⁻¹) := by group
  change β p.1⁻¹ (star (ξ (x * (p.1 : G) * (p.1 : G)⁻¹))) *
    β p.2⁻¹ (η (x * (p.1 : G) * (p.2 : G)⁻¹)) = β p.1⁻¹ (_ * _)
  rw [map_mul (β p.1⁻¹), ← β.mul_apply, ← h₃, h₁, h₂]

def evaluation (x : G) : Induced L β →⋆ₙₐ[ℂ] D where
  toFun f := (f.val : G →ᵇ D) x
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [CompactSpace L] [MeasurableSpace L] [BorelSpace L] [β.StronglyContinuous] in
@[simp] theorem evaluation_apply (x : G) (f : Induced L β) :
    evaluation L β x f = (f.val : G →ᵇ D) x := rfl

def pointRepresentation (x : G) : Induced L β →⋆ₙₐ[ℂ] (H →L[ℂ] H) := π.comp (evaluation L β x)

abbrev inducedCovariant : CovariantRepresentation (inducedAction L β) (Lp H 2 μ) :=
  haarRegularCovariant (inducedAction L β) μ (pointRepresentation L β π 1).toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π 1))

def inducedElement (Φ : C_c(G, Induced L β)) : HaarCrossedProduct (inducedAction L β) μ :=
  HaarCrossedProduct.ofIntegrable Φ (Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport)

def inducedIntegrated :
    HaarCrossedProduct (inducedAction L β) μ →ₙₐ[ℂ] (Lp H 2 μ →L[ℂ] Lp H 2 μ) :=
  (inducedCovariant μ L β π).integratedHaarAlgHom μ

omit [μ.InnerRegular] [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] [β.StronglyContinuous] in
theorem inner_inducedIntegrated (Φ : C_c(G, Induced L β)) (w z : Lp H 2 μ) :
    ⟪w, inducedIntegrated μ L β π (inducedElement μ L β Φ) z⟫_ℂ =
      ∫ g, ∫ x, ⟪w x, π (((Φ g).val : G →ᵇ D) x) (z (g⁻¹ * x))⟫_ℂ ∂μ ∂μ := by
  have hf : Integrable (inducedElement μ L β Φ : G → Induced L β) μ := HaarCrossedProduct.integrable _
  have hae : (inducedElement μ L β Φ : G → Induced L β) =ᵐ[μ] Φ := HaarCrossedProduct.coe_ofIntegrable _ _
  change ⟪w, ∫ g, (inducedCovariant μ L β π).homogeneous g (inducedElement μ L β Φ g) z ∂μ⟫_ℂ = _
  rw [← integral_inner ((inducedCovariant μ L β π).integrable_homogeneous_apply μ hf z)]
  refine integral_congr_ae ?_
  filter_upwards [hae] with g hg
  rw [hg]
  change ⟪w, haarRegularDiagonal (inducedAction L β) μ
    (pointRepresentation L β π 1).toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π 1)) (Φ g)
    (haarRegularShift (𝕜 := ℂ) μ g z)⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [haarRegularDiagonal_ae (inducedAction L β) μ
    (pointRepresentation L β π 1).toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π 1)) (Φ g)
    (haarRegularShift (𝕜 := ℂ) μ g z), haarRegularShift_ae (𝕜 := ℂ) μ g z] with x h₁ h₂
  rw [h₁, h₂]
  have h : ((inducedAction L β x⁻¹ (Φ g)).val : G →ᵇ D) 1 = ((Φ g).val : G →ᵇ D) x := by
    rw [inducedAction_apply, inv_inv, mul_one]
  change ⟪w x, π (((inducedAction L β x⁻¹ (Φ g)).val : G →ᵇ D) 1) (z (g⁻¹ * x))⟫_ℂ = _
  rw [h]

def moduleLeftValue (Φ : C_c(G, Induced L β)) (ξ : C_c(G, D)) (y : G) : D :=
  ∫ g, ((Φ g).val : G →ᵇ D) y * ξ (g⁻¹ * y) ∂μ

omit [IsTopologicalGroup G] [β.StronglyContinuous] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [CompactSpace L] [MeasurableSpace L] [BorelSpace L] in
theorem continuous_sectionValue {X : Type*} [TopologicalSpace X] (Φ : C_c(G, Induced L β))
    {f g : X → G} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => ((Φ (f x)).val : G →ᵇ D) (g x) :=
  continuous_eval.comp ((continuous_subtype_val.comp (Φ.continuous.comp hf)).prodMk hg)

omit [β.StronglyContinuous] [T2Space G] [InnerRegular μ] [CompactSpace L] [MeasurableSpace L] [BorelSpace L] in
theorem continuous_moduleLeftValue (Φ : C_c(G, Induced L β)) (ξ : C_c(G, D)) :
    Continuous (moduleLeftValue μ L β Φ ξ) := by
  have hc : Continuous fun p : G × G => ((Φ p.2).val : G →ᵇ D) p.1 * ξ (p.2⁻¹ * p.1) :=
    (continuous_sectionValue L β Φ continuous_snd continuous_fst).mul
      (ξ.continuous.comp (continuous_snd.inv.mul continuous_fst))
  have h := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun (y g : G) => ((Φ g).val : G →ᵇ D) y * ξ (g⁻¹ * y)) hc Φ.hasCompactSupport.isCompact
  have he : moduleLeftValue μ L β Φ ξ = fun y => ∫ g in tsupport Φ,
      ((Φ g).val : G →ᵇ D) y * ξ (g⁻¹ * y) ∂μ := by
    funext y
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hg]
    exact zero_mul _
  rw [he]
  exact h

def moduleLeft (Φ : C_c(G, Induced L β)) (ξ : C_c(G, D)) : C_c(G, D) where
  toFun := moduleLeftValue μ L β Φ ξ
  continuous_toFun := continuous_moduleLeftValue μ L β Φ ξ
  hasCompactSupport' := by
    refine HasCompactSupport.intro
      (Φ.hasCompactSupport.isCompact.mul ξ.hasCompactSupport.isCompact) fun y hy => ?_
    have h (g : G) : ((Φ g).val : G →ᵇ D) y * ξ (g⁻¹ * y) = 0 := by
      by_cases hg : g ∈ tsupport Φ
      · have hz : ξ (g⁻¹ * y) = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hy ⟨g, hg, _, h, mul_inv_cancel_left g y⟩
        rw [hz, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hg]
        exact zero_mul _
    simp only [moduleLeftValue, h, integral_zero]

omit [μ.InnerRegular] in
theorem integrated_comp_creation (Φ : C_c(G, Induced L β)) (ξ : C_c(G, D)) :
    (inducedIntegrated μ L β π (inducedElement μ L β Φ)).comp (creation μ L ν β π ξ) =
      creation μ L ν β π (moduleLeft μ L β Φ ξ) := by
  refine ContinuousLinearMap.ext fun h => ext_inner_left ℂ fun w => ?_
  rw [ContinuousLinearMap.comp_apply, inner_inducedIntegrated, creation, creation]
  set κ := creationKernel L β π ξ with hκ
  set V : G → H := fun y => ∫ m, κ (y, m) (h m) ∂ν with hV
  have hVc : Continuous V := continuous_kernelValue κ h
  have hVs : HasCompactSupport V := hasCompactSupport_kernelValue κ h
  have hae (g : G) : (fun x => ⟪w x, π (((Φ g).val : G →ᵇ D) x) (kernelCLM μ ν κ h (g⁻¹ * x))⟫_ℂ) =ᵐ[μ]
      fun x => ⟪w x, π (((Φ g).val : G →ᵇ D) x) (V (g⁻¹ * x))⟫_ℂ := by
    filter_upwards [(measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae
      (kernelCLM_ae μ ν κ h)] with x hx
    rw [hx]
  have hΦc : Continuous fun p : G × G => π (((Φ p.1).val : G →ᵇ D) p.2) :=
    (continuous_representation π).comp (continuous_sectionValue L β Φ continuous_fst continuous_snd)
  obtain ⟨C, hC⟩ := Φ.hasCompactSupport.exists_bound_of_continuous Φ.continuous
  obtain ⟨M, hM⟩ := hVs.exists_bound_of_continuous hVc
  have hS : IsCompact (tsupport Φ * tsupport V) :=
    Φ.hasCompactSupport.isCompact.mul hVs.isCompact
  have hint : Integrable (fun p : G × G =>
      ⟪w p.2, π (((Φ p.1).val : G →ᵇ D) p.2) (V (p.1⁻¹ * p.2))⟫_ℂ) (μ.prod μ) := by
    have h₁ : Integrable ((tsupport Φ).indicator fun _ => (1 : ℝ)) μ :=
      (integrableOn_const Φ.hasCompactSupport.isCompact.measure_lt_top.ne).integrable_indicator
        (isClosed_tsupport _).measurableSet
    have h₂ : Integrable ((tsupport Φ * tsupport V).indicator fun x => ‖w x‖) μ := by
      have hw : IntegrableOn (fun x => ‖w x‖) (tsupport Φ * tsupport V) μ :=
        (((Lp.memLp w).locallyIntegrable one_le_two).integrableOn_isCompact hS).norm
      exact hw.integrable_indicator hS.measurableSet
    have hm : AEStronglyMeasurable (fun p : G × G =>
        ⟪w p.2, π (((Φ p.1).val : G →ᵇ D) p.2) (V (p.1⁻¹ * p.2))⟫_ℂ) (μ.prod μ) :=
      (Lp.aestronglyMeasurable w).comp_snd.inner ((hΦc.clm_apply
        (hVc.comp (continuous_fst.inv.mul continuous_snd))).aestronglyMeasurable)
    refine ((h₁.mul_prod h₂).const_mul (C * M)).mono' hm (ae_of_all _ fun p => ?_)
    have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 1)
    by_cases hg : p.1 ∈ tsupport Φ
    · by_cases hx : p.2 ∈ tsupport Φ * tsupport V
      · rw [indicator_of_mem hg, indicator_of_mem hx, one_mul]
        refine (norm_inner_le_norm _ _).trans ?_
        rw [mul_comm (C * M)]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (π (((Φ p.1).val : G →ᵇ D) p.2)).le_of_opNorm_le_of_le ?_ (hM _)
        exact (NonUnitalStarAlgHom.norm_apply_le π _).trans
          ((Induced.norm_apply_le (Φ p.1) p.2).trans (hC _))
      · have hz : V (p.1⁻¹ * p.2) = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hx ⟨p.1, hg, _, h, mul_inv_cancel_left _ _⟩
        rw [hz, map_zero, inner_zero_right, norm_zero, indicator_of_notMem hx, mul_zero, mul_zero]
    · have hz : ((Φ p.1).val : G →ᵇ D) p.2 = 0 := by
        rw [image_eq_zero_of_notMem_tsupport hg]
        rfl
      rw [hz, map_zero, zero_apply, inner_zero_right, norm_zero, indicator_of_notMem hg, zero_mul,
        mul_zero]
  calc
    _ = ∫ g, ∫ x, ⟪w x, π (((Φ g).val : G →ᵇ D) x) (V (g⁻¹ * x))⟫_ℂ ∂μ ∂μ :=
      integral_congr_ae (ae_of_all _ fun g => integral_congr_ae (hae g))
    _ = ∫ x, ∫ g, ⟪w x, π (((Φ g).val : G →ᵇ D) x) (V (g⁻¹ * x))⟫_ℂ ∂μ ∂μ :=
      integral_integral_swap hint
    _ = _ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [kernelCLM_ae μ ν (creationKernel L β π (moduleLeft μ L β Φ ξ)) h] with x hx
      rw [hx]
      have hgx : Continuous fun g => π (((Φ g).val : G →ᵇ D) x) (V (g⁻¹ * x)) :=
        ((continuous_representation π).comp
          (continuous_sectionValue L β Φ continuous_id continuous_const)).clm_apply
          (hVc.comp (continuous_inv.mul continuous_const))
      have hgs : HasCompactSupport fun g => π (((Φ g).val : G →ᵇ D) x) (V (g⁻¹ * x)) := by
        refine HasCompactSupport.intro Φ.hasCompactSupport.isCompact fun g hg => ?_
        have hz : ((Φ g).val : G →ᵇ D) x = 0 := by
          rw [image_eq_zero_of_notMem_tsupport hg]
          rfl
        rw [hz, map_zero, zero_apply]
      rw [integral_inner (hgx.integrable_of_hasCompactSupport hgs)]
      congr 1
      have hjoint : Integrable (fun p : G × L =>
          π (((Φ p.1).val : G →ᵇ D) x) (κ (p.1⁻¹ * x, p.2) (h p.2))) (μ.prod ν) := by
        obtain ⟨K, hK₀, hK⟩ := exists_kernel_bound κ
        have h₁ : Integrable ((tsupport Φ).indicator fun _ => (1 : ℝ)) μ :=
          (integrableOn_const Φ.hasCompactSupport.isCompact.measure_lt_top.ne).integrable_indicator
            (isClosed_tsupport _).measurableSet
        have h₂ : Integrable (fun m => ‖h m‖) ν := ((Lp.memLp h).integrable one_le_two).norm
        have hm : AEStronglyMeasurable (fun p : G × L =>
            π (((Φ p.1).val : G →ᵇ D) x) (κ (p.1⁻¹ * x, p.2) (h p.2))) (μ.prod ν) := by
          have hc₁ : Continuous fun p : G × L => π (((Φ p.1).val : G →ᵇ D) x) :=
            (continuous_representation π).comp
              (continuous_sectionValue L β Φ continuous_fst continuous_const)
          have hc₂ : Continuous fun p : G × L => κ (p.1⁻¹ * x, p.2) :=
            κ.continuous.comp ((continuous_fst.inv.mul continuous_const).prodMk continuous_snd)
          exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
            (hc₁.aestronglyMeasurable.prodMk ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
              (hc₂.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable h).comp_snd)))
        refine ((h₁.mul_prod h₂).const_mul (C * K)).mono' hm (ae_of_all _ fun p => ?_)
        by_cases hg : p.1 ∈ tsupport Φ
        · rw [indicator_of_mem hg, one_mul, mul_assoc]
          refine (π (((Φ p.1).val : G →ᵇ D) x)).le_of_opNorm_le_of_le ?_
            ((κ (p.1⁻¹ * x, p.2)).le_of_opNorm_le (hK _) _)
          exact (NonUnitalStarAlgHom.norm_apply_le π _).trans
            ((Induced.norm_apply_le (Φ p.1) x).trans (hC _))
        · have hz : ((Φ p.1).val : G →ᵇ D) x = 0 := by
            rw [image_eq_zero_of_notMem_tsupport hg]
            rfl
          rw [hz, map_zero, zero_apply, norm_zero, indicator_of_notMem hg, zero_mul, mul_zero]
      calc
        _ = ∫ g, ∫ m, π (((Φ g).val : G →ᵇ D) x) (κ (g⁻¹ * x, m) (h m)) ∂ν ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun g => ?_)
          exact ((π (((Φ g).val : G →ᵇ D) x)).integral_comp_comm
            (integrable_kernel κ h (g⁻¹ * x))).symm
        _ = ∫ m, ∫ g, π (((Φ g).val : G →ᵇ D) x) (κ (g⁻¹ * x, m) (h m)) ∂μ ∂ν :=
          integral_integral_swap hjoint
        _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun m => ?_)
          have hF : Continuous fun g => ((Φ g).val : G →ᵇ D) x * β m⁻¹ (ξ (g⁻¹ * x * (m : G)⁻¹)) :=
            (continuous_sectionValue L β Φ continuous_id continuous_const).mul
              (continuous_actionComp L β continuous_const
                (ξ.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_const)))
          have hFs : HasCompactSupport fun g =>
              ((Φ g).val : G →ᵇ D) x * β m⁻¹ (ξ (g⁻¹ * x * (m : G)⁻¹)) := by
            refine HasCompactSupport.intro Φ.hasCompactSupport.isCompact fun g hg => ?_
            have hz : ((Φ g).val : G →ᵇ D) x = 0 := by
              rw [image_eq_zero_of_notMem_tsupport hg]
              rfl
            rw [hz, zero_mul]
          have hFi := hF.integrable_of_hasCompactSupport (μ := μ) hFs
          have he : (fun g => π (((Φ g).val : G →ᵇ D) x) (κ (g⁻¹ * x, m) (h m))) =
              fun g => π (((Φ g).val : G →ᵇ D) x * β m⁻¹ (ξ (g⁻¹ * x * (m : G)⁻¹))) (h m) := by
            funext g
            rw [map_mul π]
            rfl
          have hpi : Integrable (fun g => π (((Φ g).val : G →ᵇ D) x *
              β m⁻¹ (ξ (g⁻¹ * x * (m : G)⁻¹)))) μ := (representationLinear π).integrable_comp hFi
          change ∫ g, π (((Φ g).val : G →ᵇ D) x) (κ (g⁻¹ * x, m) (h m)) ∂μ =
            π (β m⁻¹ (moduleLeftValue μ L β Φ ξ (x * (m : G)⁻¹))) (h m)
          rw [he, ← integral_apply hpi, ← representation_integral π hFi]
          congr 2
          have hFi' : Integrable (fun g => ((Φ g).val : G →ᵇ D) (x * (m : G)⁻¹) *
              ξ (g⁻¹ * (x * (m : G)⁻¹))) μ := by
            refine Continuous.integrable_of_hasCompactSupport
              ((continuous_sectionValue L β Φ continuous_id continuous_const).mul
                (ξ.continuous.comp (continuous_inv.mul continuous_const)))
              (HasCompactSupport.intro Φ.hasCompactSupport.isCompact fun g hg => ?_)
            have hz : ((Φ g).val : G →ᵇ D) (x * (m : G)⁻¹) = 0 := by
              rw [image_eq_zero_of_notMem_tsupport hg]
              rfl
            rw [hz, zero_mul]
          rw [moduleLeftValue, action_integral L β hFi']
          refine integral_congr_ae (ae_of_all _ fun g => ?_)
          have h₁ : ((Φ g).val : G →ᵇ D) x = β m⁻¹ (((Φ g).val : G →ᵇ D) (x * (m : G)⁻¹)) := by
            have hr := Induced.apply_mul (Φ g) (x * (m : G)⁻¹) m
            rw [inv_mul_cancel_right] at hr
            exact hr
          change _ = β m⁻¹ (((Φ g).val : G →ᵇ D) (x * (m : G)⁻¹) * ξ (g⁻¹ * (x * (m : G)⁻¹)))
          beta_reduce
          rw [map_mul (β m⁻¹), ← h₁, ← mul_assoc g⁻¹ x]

structure InvariantKernel where
  val : C_c(G × G, D)
  invariant : ∀ (x y : G) (m : L), val (x * m, y * m) = β m⁻¹ (val (x, y))

variable {μ L β}

def sectionValue (K : InvariantKernel L β) (g x : G) : D :=
  (modularFunction (g⁻¹ * x) : ℂ) • K.val (x, g⁻¹ * x)

include μ in
omit [CompactSpace ↥L] [β.PreservesStar] [InnerRegular μ] [β.StronglyContinuous] [MeasurableSpace L] [BorelSpace L] in
theorem continuous_sectionKernelValue (K : InvariantKernel L β) :
    Continuous fun p : G × G => sectionValue K p.1 p.2 :=
  (Complex.continuous_ofReal.comp ((continuous_modularFunction_haar μ).comp
    (continuous_fst.inv.mul continuous_snd))).smul
    (K.val.continuous.comp (continuous_snd.prodMk (continuous_fst.inv.mul continuous_snd)))

omit [CompactSpace ↥L] [β.PreservesStar] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [β.StronglyContinuous] [MeasurableSpace L] [BorelSpace L] in
theorem sectionValue_eq_zero (K : InvariantKernel L β) (g : G) {x : G}
    (hx : x ∉ Prod.fst '' tsupport K.val) : sectionValue K g x = 0 := by
  unfold sectionValue
  rw [image_eq_zero_of_notMem_tsupport (f := K.val) (fun h => hx ⟨_, h, rfl⟩), smul_zero]

include μ in
omit [CompactSpace ↥L] [β.PreservesStar] [InnerRegular μ] [β.StronglyContinuous] [MeasurableSpace L] [BorelSpace L] in
theorem exists_sectionValue_bound (K : InvariantKernel L β) :
    ∃ C : ℝ, ∀ g x : G, ‖sectionValue K g x‖ ≤ C := by
  have hs : HasCompactSupport fun p : G × G => sectionValue K p.1 p.2 := by
    refine HasCompactSupport.intro
      (((K.val.hasCompactSupport.isCompact.image continuous_fst).mul
        (K.val.hasCompactSupport.isCompact.image continuous_snd).inv).prod
        (K.val.hasCompactSupport.isCompact.image continuous_fst)) fun p hp => ?_
    by_contra h
    have hm : (p.2, p.1⁻¹ * p.2) ∈ tsupport K.val := by
      refine subset_tsupport _ fun h₀ => h ?_
      unfold sectionValue
      rw [show K.val (p.2, p.1⁻¹ * p.2) = 0 from h₀, smul_zero]
    refine hp ⟨⟨p.2, ⟨_, hm, rfl⟩, (p.1⁻¹ * p.2)⁻¹, ?_, by group⟩, ⟨_, hm, rfl⟩⟩
    rw [Set.mem_inv, inv_inv]
    exact ⟨_, hm, rfl⟩
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous (continuous_sectionKernelValue (μ := μ) K)
  exact ⟨C, fun g x => hC (g, x)⟩

variable (μ) in
def sectionElement (K : InvariantKernel L β) (g : G) : Induced L β :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (sectionValue K g)
    ((continuous_sectionKernelValue (μ := μ) K).comp (Continuous.prodMk_right g))
    (exists_sectionValue_bound (μ := μ) K).choose
    fun x => (exists_sectionValue_bound (μ := μ) K).choose_spec g x, fun x m => by
      change sectionValue K g (x * m) = β m⁻¹ (sectionValue K g x)
      unfold sectionValue
      rw [← mul_assoc, modularFunction_mul_subgroup μ L, K.invariant, β.map_smul], fun ε hε => by
      refine ⟨QuotientGroup.mk '' (Prod.fst '' tsupport K.val),
        (K.val.hasCompactSupport.isCompact.image continuous_fst).image QuotientGroup.continuous_mk,
        fun x hx => ?_⟩
      change ‖sectionValue K g x‖ < ε
      rw [sectionValue_eq_zero K g (fun h => hx ⟨x, h, rfl⟩), norm_zero]
      exact hε⟩

omit [InnerRegular μ] [β.StronglyContinuous] [MeasurableSpace L] [BorelSpace L] in
@[simp] theorem sectionElement_apply (K : InvariantKernel L β) (g x : G) :
    ((sectionElement μ K g).val : G →ᵇ D) x = sectionValue K g x := rfl

omit [InnerRegular μ] [β.StronglyContinuous] [MeasurableSpace L] [BorelSpace L] in
theorem continuous_sectionElement (K : InvariantKernel L β) : Continuous (sectionElement μ K) := by
  refine continuous_iff_continuousAt.mpr fun g₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hS : IsCompact (Prod.fst '' tsupport K.val) :=
    K.val.hasCompactSupport.isCompact.image continuous_fst
  have h : ∀ᶠ g in 𝓝 g₀, ∀ x ∈ Prod.fst '' tsupport K.val,
      ‖sectionValue K g x - sectionValue K g₀ x‖ < ε / 2 := by
    refine hS.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun p : G × G => ‖sectionValue K p.1 p.2 - sectionValue K g₀ p.2‖ :=
      ((continuous_sectionKernelValue (μ := μ) K).sub
        ((continuous_sectionKernelValue (μ := μ) K).comp (continuous_const.prodMk continuous_snd))).norm
    refine (hc.continuousAt (x := (g₀, x))).eventually (gt_mem_nhds ?_)
    simp only [sub_self, norm_zero]
    exact half_pos hε
  filter_upwards [h] with g hg
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  change ‖((sectionElement μ K g).val : G →ᵇ D) - (sectionElement μ K g₀).val‖ ≤ ε / 2
  refine (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x => ?_
  change ‖sectionValue K g x - sectionValue K g₀ x‖ ≤ ε / 2
  by_cases hx : x ∈ Prod.fst '' tsupport K.val
  · exact (hg x hx).le
  · rw [sectionValue_eq_zero K g hx, sectionValue_eq_zero K g₀ hx, sub_zero, norm_zero]
    exact (half_pos hε).le

variable (μ) in
def sectionKernel (K : InvariantKernel L β) : C_c(G, Induced L β) where
  toFun := sectionElement μ K
  continuous_toFun := continuous_sectionElement K
  hasCompactSupport' := by
    refine HasCompactSupport.intro
      ((K.val.hasCompactSupport.isCompact.image continuous_fst).mul
        (K.val.hasCompactSupport.isCompact.image continuous_snd).inv) fun g hg => ?_
    refine Subtype.ext (BoundedContinuousFunction.ext fun x => ?_)
    change sectionValue K g x = 0
    by_contra h
    have hm : (x, g⁻¹ * x) ∈ tsupport K.val := by
      refine subset_tsupport _ fun h₀ => h ?_
      unfold sectionValue
      rw [show K.val (x, g⁻¹ * x) = 0 from h₀, smul_zero]
    refine hg ⟨x, ⟨_, hm, rfl⟩, (g⁻¹ * x)⁻¹, ?_, by group⟩
    rw [Set.mem_inv, inv_inv]
    exact ⟨_, hm, rfl⟩

def mapKernel (K : C_c(G × G, D)) : C_c(G × G, H →L[ℂ] H) where
  toFun p := π (K p)
  continuous_toFun := (continuous_representation π).comp K.continuous
  hasCompactSupport' := K.hasCompactSupport.comp_left (map_zero π)

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
@[simp] theorem mapKernel_apply (K : C_c(G × G, D)) (p : G × G) : mapKernel π K p = π (K p) := rfl

omit [MeasurableSpace ↥L] [BorelSpace ↥L] [β.StronglyContinuous] in
theorem integrated_sectionKernel (K : InvariantKernel L β) :
    inducedIntegrated μ L β π (inducedElement μ L β (sectionKernel μ K)) =
      kernelCLM μ μ (mapKernel π K.val) := by
  refine ContinuousLinearMap.ext fun z => ext_inner_left ℂ fun w => ?_
  rw [inner_inducedIntegrated, inner_kernelCLM]
  have hsupp : IsCompact (Prod.fst '' tsupport K.val) :=
    K.val.hasCompactSupport.isCompact.image continuous_fst
  have hint : Integrable (fun p : G × G =>
      ⟪w p.2, π (sectionValue K p.1 p.2) (z (p.1⁻¹ * p.2))⟫_ℂ) (μ.prod μ) := by
    obtain ⟨C, hC⟩ := exists_sectionValue_bound (μ := μ) K
    have h₁ : MemLp (fun p : G × G => (tsupport (sectionKernel μ K)).indicator (fun _ => (1 : ℝ)) p.1 *
        (Prod.fst '' tsupport K.val).indicator (fun x => ‖w x‖) p.2) 1 (μ.prod μ) := by
      refine memLp_one_iff_integrable.mpr (Integrable.mul_prod ?_ ?_)
      · exact (integrableOn_const
          (sectionKernel μ K).hasCompactSupport.isCompact.measure_lt_top.ne).integrable_indicator
          (isClosed_tsupport _).measurableSet
      · have hw : IntegrableOn (fun x => ‖w x‖) (Prod.fst '' tsupport K.val) μ :=
          (((Lp.memLp w).locallyIntegrable one_le_two).integrableOn_isCompact hsupp).norm
        exact hw.integrable_indicator hsupp.measurableSet
    have hm : AEStronglyMeasurable (fun p : G × G =>
        ⟪w p.2, π (sectionValue K p.1 p.2) (z (p.1⁻¹ * p.2))⟫_ℂ) (μ.prod μ) := by
      refine (Lp.aestronglyMeasurable w).comp_snd.inner ?_
      exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (((continuous_representation π).comp
          (continuous_sectionKernelValue (μ := μ) K)).aestronglyMeasurable.prodMk
          (((Lp.aestronglyMeasurable z).comp_snd).comp_measurePreserving
            (measurePreserving_prod_inv_mul μ μ)))
    have hz : Integrable (fun p : G × G => (tsupport (sectionKernel μ K)).indicator
        (fun _ => (1 : ℝ)) p.1 * (Prod.fst '' tsupport K.val).indicator (fun x => ‖w x‖) p.2 *
        ‖z (p.1⁻¹ * p.2)‖) (μ.prod μ) := by
      have hz₂ : MemLp (fun p : G × G => (tsupport (sectionKernel μ K)).indicator
          (fun _ => (1 : ℝ)) p.1 * ‖z (p.1⁻¹ * p.2)‖) 2 (μ.prod μ) := by
        have hi : MemLp ((tsupport (sectionKernel μ K)).indicator fun _ => (1 : ℝ)) 2 μ :=
          memLp_indicator_const 2 (isClosed_tsupport _).measurableSet.nullMeasurableSet (1 : ℝ)
            (Or.inr (sectionKernel μ K).hasCompactSupport.isCompact.measure_lt_top.ne)
        have hmz : AEStronglyMeasurable (fun p : G × G => (tsupport (sectionKernel μ K)).indicator
            (fun _ => (1 : ℝ)) p.1 * ‖z (p.1⁻¹ * p.2)‖) (μ.prod μ) :=
          hi.aestronglyMeasurable.comp_fst.mul
            (((Lp.aestronglyMeasurable z).comp_snd).comp_measurePreserving
              (measurePreserving_prod_inv_mul μ μ)).norm
        have hsq : Integrable (fun p : G × G => ((tsupport (sectionKernel μ K)).indicator
            (fun _ => (1 : ℝ)) p.1) ^ 2 * ‖z p.2‖ ^ 2) (μ.prod μ) :=
          Integrable.mul_prod hi.integrable_sq ((Lp.memLp z).norm.integrable_sq)
        refine (memLp_two_iff_integrable_sq hmz).mpr ?_
        have hp := (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable hsq
        refine hp.congr (ae_of_all _ fun p => ?_)
        simp only [mul_pow]
        rfl
      have hw₂ : MemLp (fun p : G × G => (tsupport (sectionKernel μ K)).indicator
          (fun _ => (1 : ℝ)) p.1 * (Prod.fst '' tsupport K.val).indicator (fun x => ‖w x‖) p.2) 2
          (μ.prod μ) := by
        have hi : MemLp ((tsupport (sectionKernel μ K)).indicator fun _ => (1 : ℝ)) 2 μ :=
          memLp_indicator_const 2 (isClosed_tsupport _).measurableSet.nullMeasurableSet (1 : ℝ)
            (Or.inr (sectionKernel μ K).hasCompactSupport.isCompact.measure_lt_top.ne)
        have hj : MemLp ((Prod.fst '' tsupport K.val).indicator fun x => ‖w x‖) 2 μ :=
          (Lp.memLp w).norm.indicator hsupp.measurableSet.nullMeasurableSet
        refine (memLp_two_iff_integrable_sq (hi.aestronglyMeasurable.comp_fst.mul
          hj.aestronglyMeasurable.comp_snd)).mpr ?_
        refine (Integrable.mul_prod hi.integrable_sq hj.integrable_sq).congr (ae_of_all _ fun p => ?_)
        simp only [Pi.mul_apply, mul_pow]
      refine (hw₂.integrable_mul hz₂).congr (ae_of_all _ fun p => ?_)
      simp only [Pi.mul_apply]
      by_cases hp : p.1 ∈ tsupport (sectionKernel μ K)
      · simp only [indicator_of_mem hp, one_mul]
      · simp only [indicator_of_notMem hp, zero_mul]
    refine (hz.const_mul C).mono' hm (ae_of_all _ fun p => ?_)
    have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 1 1)
    by_cases hx : p.2 ∈ Prod.fst '' tsupport K.val
    · by_cases hg : p.1 ∈ tsupport (sectionKernel μ K)
      · rw [indicator_of_mem hg, indicator_of_mem hx, one_mul]
        refine (norm_inner_le_norm _ _).trans ?_
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (π (sectionValue K p.1 p.2)).le_of_opNorm_le
          ((NonUnitalStarAlgHom.norm_apply_le π _).trans (hC _ _)) _
      · have h0 : sectionValue K p.1 p.2 = 0 := by
          have h := image_eq_zero_of_notMem_tsupport hg
          exact congrArg (fun f : Induced L β => (f.val : G →ᵇ D) p.2) h
        rw [h0, map_zero, zero_apply, inner_zero_right, norm_zero, indicator_of_notMem hg,
          zero_mul, zero_mul, mul_zero]
    · rw [sectionValue_eq_zero K _ hx, map_zero, zero_apply, inner_zero_right, norm_zero,
        indicator_of_notMem hx, mul_zero, zero_mul, mul_zero]
  calc
    _ = ∫ g, ∫ x, ⟪w x, π (sectionValue K g x) (z (g⁻¹ * x))⟫_ℂ ∂μ ∂μ := rfl
    _ = ∫ x, ∫ g, ⟪w x, π (sectionValue K g x) (z (g⁻¹ * x))⟫_ℂ ∂μ ∂μ :=
      integral_integral_swap hint
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change ∫ g, _ ∂μ = ∫ y, _ ∂μ
      rw [integral_eq_integral_modular μ _ x]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have he : (x * y⁻¹)⁻¹ * x = y := by group
      change (modularCharacter y : ℝ) • ⟪w x, π (sectionValue K (x * y⁻¹) x) (z ((x * y⁻¹)⁻¹ * x))⟫_ℂ =
        ⟪w x, π (K.val (x, y)) (z y)⟫_ℂ
      have hv : sectionValue K (x * y⁻¹) x = (modularFunction y : ℂ) • K.val (x, y) := by
        unfold sectionValue
        rw [he]
      have h₁ : (modularCharacter y : ℝ) * modularFunction y = 1 := by
        unfold modularFunction
        rw [← NNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, NNReal.coe_one]
      rw [he, hv, map_smul, _root_.smul_apply, inner_smul_right, Complex.real_smul,
        ← mul_assoc, ← Complex.ofReal_mul, h₁, Complex.ofReal_one, one_mul]

variable (β)

def averageValue (K : C_c(G × G, D)) (p : G × G) : D :=
  ∫ m : L, β m (K (p.1 * m, p.2 * m)) ∂ν

omit [MeasurableSpace G] [BorelSpace G] [IsHaarMeasure ν] [β.PreservesStar] in
theorem continuous_averageValue (K : C_c(G × G, D)) : Continuous (averageValue ν β K) := by
  have hc : Continuous fun z : (G × G) × L => β z.2 (K (z.1.1 * z.2, z.1.2 * z.2)) := by
    refine continuous_actionComp L β continuous_snd (K.continuous.comp ?_)
    exact ((continuous_fst.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).prodMk
      ((continuous_snd.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun (q : G × G) (m : L) => β m (K (q.1 * m, q.2 * m))) hc isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [CompactSpace ↥L] [BorelSpace ↥L] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsHaarMeasure ν] [β.PreservesStar]
  [β.StronglyContinuous] [IsProbabilityMeasure ν] in
theorem averageValue_eq_zero (K : C_c(G × G, D)) {S : Set (G × G)} (hK : tsupport K ⊆ S)
    {p : G × G} (hp : p ∉ (fun q : (G × G) × L => (q.1.1 * (q.2 : G)⁻¹, q.1.2 * (q.2 : G)⁻¹)) ''
      (S ×ˢ univ)) : averageValue ν β K p = 0 := by
  have h (m : L) : β m (K (p.1 * m, p.2 * m)) = 0 := by
    have hz : K (p.1 * m, p.2 * m) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => hp ?_
      refine ⟨((p.1 * m, p.2 * m), m), ⟨hK h, mem_univ _⟩, ?_⟩
      simp
    rw [hz]
    exact map_zero _
  simp only [averageValue, h, integral_zero]

def average (K : C_c(G × G, D)) : InvariantKernel L β where
  val :=
    { toFun := averageValue ν β K
      continuous_toFun := continuous_averageValue (L := L) ν β K
      hasCompactSupport' := by
        have hc : Continuous fun q : (G × G) × L =>
            (q.1.1 * (q.2 : G)⁻¹, q.1.2 * (q.2 : G)⁻¹) :=
          ((continuous_fst.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd).inv).prodMk
            ((continuous_snd.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd).inv)
        exact HasCompactSupport.intro ((K.hasCompactSupport.isCompact.prod isCompact_univ).image hc)
          fun p hp => averageValue_eq_zero (L := L) ν β K subset_rfl hp }
  invariant x y k := by
    have := isMulRightInvariant_subgroup L ν
    change averageValue ν β K (x * k, y * k) = β k⁻¹ (averageValue ν β K (x, y))
    have hi : Integrable (fun m : L => β m (K (x * m, y * m))) ν :=
      (continuous_actionComp L β continuous_id (K.continuous.comp
        ((continuous_const.mul continuous_subtype_val).prodMk
          (continuous_const.mul continuous_subtype_val)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold averageValue
    rw [action_integral L β hi, ← integral_mul_left_eq_self
      (fun m : L => β k⁻¹ (β m (K (x * m, y * m)))) k]
    refine integral_congr_ae (ae_of_all _ fun m => ?_)
    change β m (K (x * k * m, y * k * m)) = β k⁻¹ (β (k * m) (K (x * ((k * m : L) : G),
      y * ((k * m : L) : G))))
    rw [← β.mul_apply, inv_mul_cancel_left, MulMemClass.coe_mul, mul_assoc, mul_assoc]

def outerKernel (ξ η : C_c(G, D)) : C_c(G × G, D) where
  toFun p := ξ p.1 * star (η p.2)
  continuous_toFun := (ξ.continuous.comp continuous_fst).mul (η.continuous.comp continuous_snd).star
  hasCompactSupport' := by
    refine HasCompactSupport.intro (ξ.hasCompactSupport.isCompact.prod η.hasCompactSupport.isCompact)
      fun p hp => ?_
    by_cases h : p.1 ∈ tsupport ξ
    · rw [image_eq_zero_of_notMem_tsupport (f := η) (fun h' => hp ⟨h, h'⟩), star_zero, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]

theorem creation_comp_adjoint_creation (ξ η : C_c(G, D)) :
    (creation μ L ν β π ξ).comp (adjoint (creation μ L ν β π η)) =
      inducedIntegrated μ L β π
        (inducedElement μ L β (sectionKernel μ (average (L := L) ν β (outerKernel ξ η)))) := by
  have := isInvInvariant_subgroup L ν
  rw [integrated_sectionKernel, creation, creation, adjoint_kernelCLM, kernelCLM_comp]
  congr 1
  ext p : 1
  change ∫ m, (π (β m⁻¹ (ξ (p.1 * (m : G)⁻¹)))).comp
      (star (π (β m⁻¹ (η (p.2 * (m : G)⁻¹))))) ∂ν =
    π (averageValue ν β (outerKernel ξ η) p)
  have hc : Continuous fun m : L => β m (ξ (p.1 * m) * star (η (p.2 * m))) :=
    continuous_actionComp L β continuous_id
      ((ξ.continuous.comp (continuous_const.mul continuous_subtype_val)).mul
        (η.continuous.comp (continuous_const.mul continuous_subtype_val)).star)
  have hi := hc.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  change _ = π (∫ m : L, β m (ξ (p.1 * m) * star (η (p.2 * m))) ∂ν)
  rw [representation_integral π hi, ← integral_inv_eq_self
    (fun m : L => π (β m (ξ (p.1 * m) * star (η (p.2 * m))))) ν]
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  change π (β m⁻¹ (ξ (p.1 * (m : G)⁻¹))) * star (π (β m⁻¹ (η (p.2 * (m : G)⁻¹)))) =
    π (β m⁻¹ (ξ (p.1 * (m : G)⁻¹) * star (η (p.2 * (m : G)⁻¹))))
  rw [← map_star π, ← IsometricAction.PreservesStar.map_star, ← map_mul π, ← map_mul (β m⁻¹)]

end Bost.Criterion.Haar.Green
