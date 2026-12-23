module

public import Bost.Criterion.Simplicial.Induce
public import Bost.Criterion.Haar.GreenOperators
public import Bost.Criterion.Haar.GreenLinking
public import Bost.Criterion.Haar.Cutoff
public import Bost.LocallyCompact.HaarInversion
public import Bost.LocallyCompact.HaarRegularCoefficientMap

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function
  Topology Filter
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace ZeroAtInfty
  Pointwise

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact Lafforgue.Dirac MeyerNest TopSide Criterion.Haar
  Criterion.Haar.Green

universe u v

theorem compactGroup_modularPower {K : Type v} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [ν.InnerRegular] (s : ℝ) (g : K) : modularPower s g = 1 := by
  have h := congrArg (fun m : Measure K => m (Set.univ : Set K))
    (map_right_mul_eq_modularCharacterFun_smul ν g⁻¹)
  have hmeas : Measurable (fun x : K => x * g⁻¹) :=
    (continuous_id.mul continuous_const).measurable
  have hm : modularCharacterFun g⁻¹ = 1 := by
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ] at h
    simpa using h.symm
  change ((modularCharacterFun g⁻¹ : ℝ) ^ s) = 1
  simp [hm]

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)] [hc : CompactSpace H]

local instance inducedModuleLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedModuleSecondCountable : SecondCountableTopology H :=
  TopologicalSpace.Subtype.secondCountableTopology (H : Set G)

variable {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

local instance inducedModuleSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]
  (X : CocompactSubspace H S) (Z : CocompactSubspace G S)
  (h : ∀ (g : G) (x : X), g • (x : S) ∈ Z) (c : Cutoff μ Z)

def moduleWeight (y : G) (z : X) : ℝ :=
  Real.sqrt (modularCharacter y : ℝ) * Real.sqrt (c.function ⟨y • (z : S), h y z⟩)

include μ in
omit hH hc [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [ProperSMul G S]
  [μ.InnerRegular] [MeasurableSpace ↥H] [BorelSpace ↥H] in
theorem continuous_moduleWeight : Continuous fun p : G × X => moduleWeight H μ X Z h c p.1 p.2 :=
  (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp
    ((continuous_modularCharacter μ).comp continuous_fst))).mul
    (Real.continuous_sqrt.comp (c.function.continuous.comp
      ((continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))

def moduleFunction (y : G) : (spaceObj (G := H) ℂ X).alg.carrier :=
  haveI := compactSpace_cocompact H X
  (⟨⟨fun z => (moduleWeight H μ X Z h c y z : ℂ),
      Complex.continuous_ofReal.comp ((continuous_moduleWeight H μ X Z h c).comp
        (continuous_const.prodMk continuous_id))⟩, by
    rw [cocompact_eq_bot]
    exact tendsto_bot⟩ : C₀(X, ℂ))

omit [ProperSMul G S] [μ.InnerRegular] [MeasurableSpace ↥H] [BorelSpace ↥H] in
theorem moduleFunction_apply (y : G) (z : X) :
    (show C₀(X, ℂ) from moduleFunction H μ X Z h c y) z =
      (moduleWeight H μ X Z h c y z : ℂ) := rfl

omit [ProperSMul G S] [μ.InnerRegular] [MeasurableSpace ↥H] [BorelSpace ↥H] in
theorem continuous_moduleFunction : Continuous (moduleFunction H μ X Z h c) := by
  change @Continuous G C₀(X, ℂ) _ _ (moduleFunction H μ X Z h c)
  have := compactSpace_cocompact H X
  refine (ZeroAtInftyContinuousMap.isometry_toBCF.isEmbedding.continuous_iff).mpr ?_
  let F : C(G × X, ℂ) := ⟨fun p => (moduleWeight H μ X Z h c p.1 p.2 : ℂ),
    Complex.continuous_ofReal.comp (continuous_moduleWeight H μ X Z h c)⟩
  exact (ContinuousMap.isometryEquivBoundedOfCompact X ℂ).continuous.comp F.curry.continuous

omit [μ.InnerRegular] [MeasurableSpace ↥H] [BorelSpace ↥H] in
theorem hasCompactSupport_moduleFunction :
    HasCompactSupport (moduleFunction H μ X Z h c) := by
  have := compactSpace_cocompact H X
  let D : Set S := range fun x : X => (x : S)
  have hD : IsCompact D := isCompact_range continuous_subtype_val
  let C : Set S := Subtype.val '' tsupport c.function
  have hC : IsCompact C := c.compactSupport.isCompact.image continuous_subtype_val
  refine HasCompactSupport.intro
    (ProperSMul.isCompact_setOfPred_inter_nonempty (G := G) hD hC) fun y hy => ?_
  change (show C₀(X, ℂ) from moduleFunction H μ X Z h c y) = 0
  refine ZeroAtInftyContinuousMap.ext fun z => ?_
  have h0 : c.function ⟨y • (z : S), h y z⟩ = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun m => hy ?_
    exact ⟨y • (z : S), smul_mem_smul_set ⟨z, rfl⟩, _, m, rfl⟩
  change ((Real.sqrt (modularCharacter y : ℝ) * Real.sqrt (c.function ⟨y • (z : S), h y z⟩) : ℝ) :
    ℂ) = 0
  rw [h0, Real.sqrt_zero, mul_zero, Complex.ofReal_zero]

def moduleVector : C_c(G, (spaceObj (G := H) ℂ X).alg.carrier) where
  toFun := moduleFunction H μ X Z h c
  continuous_toFun := continuous_moduleFunction H μ X Z h c
  hasCompactSupport' := hasCompactSupport_moduleFunction H μ X Z h c

def moduleFunctionOne : (spaceObj (G := H) ℂ X).alg.carrier :=
  haveI := compactSpace_cocompact H X
  (⟨ContinuousMap.const X 1, by
    rw [cocompact_eq_bot]
    exact tendsto_bot⟩ : C₀(X, ℂ))

def unitCutoff : Cutoff ν X where
  function := ContinuousMap.const _ 1
  compactSupport := by
    have := compactSpace_cocompact H X
    exact HasCompactSupport.of_compactSpace _
  nonneg _ := zero_le_one
  normalize _ := by simp

omit [MeasurableSpace G] [BorelSpace G] in
theorem unitCutoff_coefficient (l : H) :
    (unitCutoff H ν X).coefficient ℂ (-1/2) l = (show C₀(X, ℂ) from moduleFunctionOne H X) := by
  refine ZeroAtInftyContinuousMap.ext fun z => ?_
  change _ = (1 : ℂ)
  rw [Cutoff.coefficient_apply, compactGroup_modularPower ν]
  simp [cutoffCoefficient, unitCutoff]

include μ in
omit hH hc [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul G S]
  [ProperSMul G S] [MeasurableSpace ↥H] [BorelSpace ↥H] in
theorem integral_modular_mul_cutoff (z : X) :
    ∫ y : G, (modularCharacter y : ℝ) * c.function ⟨y • (z : S), h y z⟩ ∂μ = 1 := by
  have hz : (z : S) ∈ Z := by
    have m := h 1 z
    rwa [one_smul] at m
  have k : ∫ y : G, c.function (y⁻¹ • (⟨z, hz⟩ : Z)) ∂μ = 1 := c.normalize _
  have l : ∫ y : G, c.function (y • (⟨z, hz⟩ : Z)) ∂(μ.map fun g : G => g⁻¹) = 1 :=
    ((MeasurableEquiv.inv G).measurableEmbedding.integral_map
      (μ := μ) (fun y => c.function (y • (⟨z, hz⟩ : Z)))).trans k
  rw [map_inv_eq_withDensity_modular μ] at l
  refine (Eq.trans ?_ (integral_withDensity_eq_integral_smul
    (continuous_modularCharacter μ).measurable
    (fun y => c.function (y • (⟨z, hz⟩ : Z)))).symm).trans l
  rfl

omit [MeasurableSpace ↥H] [BorelSpace ↥H] in
theorem pairing_moduleVector (l : H) :
    pairingValue μ H (spaceObj (G := H) ℂ X).alg.action (moduleVector H μ X Z h c)
      (moduleVector H μ X Z h c) l = moduleFunctionOne H X := by
  change (show C₀(X, ℂ) from _) = (show C₀(X, ℂ) from _)
  refine ZeroAtInftyContinuousMap.ext fun z => ?_
  let ev : (spaceObj (G := H) ℂ X).alg.carrier →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun f => (show C₀(X, ℂ) from f) z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun f => by
    rw [one_mul]
    change ‖(show C₀(X, ℂ) from f) z‖ ≤ ‖(show C₀(X, ℂ) from f)‖
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (show C₀(X, ℂ) from f).toBCF.norm_coe_le_norm z
  have hF : Integrable (fun y : G => star (moduleFunction H μ X Z h c y) *
      (spaceObj (G := H) ℂ X).alg.action l (moduleFunction H μ X Z h c (y * (l : G)))) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (continuous_moduleFunction H μ X Z h c).star.mul
        (((spaceObj (G := H) ℂ X).alg.action.toContinuousLinearMap l).continuous.comp
          ((continuous_moduleFunction H μ X Z h c).comp (continuous_id.mul continuous_const)))
    · refine HasCompactSupport.intro (hasCompactSupport_moduleFunction H μ X Z h c).isCompact
        fun y hy => ?_
      rw [image_eq_zero_of_notMem_tsupport hy, star_zero, zero_mul]
  refine (ev.integral_comp_comm hF).symm.trans ?_
  have e (y : G) : ev (star (moduleFunction H μ X Z h c y) *
      (spaceObj (G := H) ℂ X).alg.action l (moduleFunction H μ X Z h c (y * (l : G)))) =
      (((modularCharacter y : ℝ) * c.function ⟨y • (z : S), h y z⟩ : ℝ) : ℂ) := by
    change star (moduleWeight H μ X Z h c y z : ℂ) *
      (moduleWeight H μ X Z h c (y * (l : G)) (l⁻¹ • z) : ℂ) = _
    have k : moduleWeight H μ X Z h c (y * (l : G)) (l⁻¹ • z) =
        moduleWeight H μ X Z h c y z := by
      unfold moduleWeight
      rw [map_mul, modularCharacter_subgroup μ H l, mul_one]
      congr 2
      refine congrArg c.function (Subtype.ext ?_)
      change (y * (l : G)) • (l : G)⁻¹ • (z : S) = y • (z : S)
      rw [mul_smul, smul_inv_smul]
    rw [k, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    unfold moduleWeight
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (NNReal.coe_nonneg _),
      Real.mul_self_sqrt (c.nonneg _)]
  rw [funext e, integral_complex_ofReal, integral_modular_mul_cutoff H μ X Z h c z,
    Complex.ofReal_one]
  rfl

theorem baseElement_pairing_moduleVector :
    baseElement H ν (spaceObj (G := H) ℂ X).alg.action
        (pairing μ H (spaceObj (G := H) ℂ X).alg.action (moduleVector H μ X Z h c)
          (moduleVector H μ X Z h c)) =
      (unitCutoff H ν X).projection ℂ (-1/2) := by
  have h₂ : ((unitCutoff H ν X).projection ℂ (-1/2) : H → C₀(X, ℂ)) =ᵐ[ν]
      (unitCutoff H ν X).coefficient ℂ (-1/2) :=
    HaarCrossedProduct.coe_ofIntegrable
      (α := zeroAtInftyAction (𝕜 := ℂ) (G := H) (X := X) (A := ℂ))
      ((unitCutoff H ν X).coefficient ℂ (-1/2)) ((unitCutoff H ν X).integrable_coefficient ℂ _)
  refine HaarCrossedProduct.ext ((HaarCrossedProduct.coe_ofIntegrable _ _).trans
    (Filter.EventuallyEq.trans (ae_of_all _ fun l => ?_) h₂.symm))
  exact (pairing_moduleVector H μ X Z h c l).trans (unitCutoff_coefficient H ν X l).symm

omit [T2Space G] [SecondCountableTopology G] hH hc [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [ContinuousSMul G S] [ProperSMul G S] [BorelSpace G]
  [μ.IsHaarMeasure] [μ.InnerRegular] [MeasurableSpace ↥H] [BorelSpace ↥H] in
theorem moduleWeight_kernel (g x : G) (z : X) :
    modularFunction (g⁻¹ * x) *
        (moduleWeight H μ X Z h c x z * moduleWeight H μ X Z h c (g⁻¹ * x) z) =
      modularPower (-1/2) g * cutoffCoefficient c.function g ⟨x • (z : S), h x z⟩ := by
  have e : g⁻¹ • (⟨x • (z : S), h x z⟩ : Z) = ⟨(g⁻¹ * x) • (z : S), h (g⁻¹ * x) z⟩ :=
    Subtype.ext (mul_smul g⁻¹ x (z : S)).symm
  rw [cutoffCoefficient, e, Real.sqrt_mul (c.nonneg _)]
  unfold moduleWeight
  set y := g⁻¹ * x with hy
  set a : ℝ := (modularCharacter x : ℝ) with ha
  set b : ℝ := (modularCharacter y : ℝ) with hb
  have hpos (w : G) : (0 : ℝ) < (modularCharacter w : ℝ) := by
    have k : (modularCharacter w : ℝ) * (modularCharacter w⁻¹ : ℝ) = 1 := by
      rw [← NNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, NNReal.coe_one]
    exact lt_of_le_of_ne (NNReal.coe_nonneg _) fun h0 => by
      rw [← h0, zero_mul] at k
      exact zero_ne_one k
  have ha0 : 0 < a := hpos x
  have hb0 : 0 < b := hpos y
  have hinv (w : G) : (modularCharacter w⁻¹ : ℝ) = (modularCharacter w : ℝ)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← NNReal.coe_mul, ← map_mul, inv_mul_cancel, map_one, NNReal.coe_one]
  have hΔy : modularFunction y = b⁻¹ := by
    unfold modularFunction
    exact hinv y
  have hΔg : modularFunction g = b / a := by
    unfold modularFunction
    have hg : g⁻¹ = y * x⁻¹ := by rw [hy, mul_inv_cancel_right]
    rw [hg, map_mul, NNReal.coe_mul, hinv x, div_eq_mul_inv]
  have hpow : modularPower (-1/2) g = Real.sqrt a / Real.sqrt b := by
    unfold modularPower
    rw [hΔg, show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg (div_nonneg hb0.le ha0.le),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div, Real.sqrt_div ha0.le]
  rw [hΔy, hpow]
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb0).ne'
  field_simp
  rw [Real.sq_sqrt hb0.le]
  ring

omit [ν.InnerRegular] [μ.InnerRegular] in
theorem sectionKernel_moduleVector :
    inducedElement μ H (spaceObj (G := H) ℂ X).alg.action
        (sectionKernel μ (average (L := H) ν (spaceObj (G := H) ℂ X).alg.action
          (outerKernel (moduleVector H μ X Z h c) (moduleVector H μ X Z h c)))) =
      HaarCrossedProduct.mapCoefficients (μ := μ)
        (inducedPull H X Z h).toHom.toNonUnitalAlgHom
        (continuous_nonUnitalCStarHom (inducedPull H X Z h).toHom)
        (inducedPull H X Z h).equivariant (c.projection ℂ (-1/2)) := by
  refine HaarCrossedProduct.ext ((HaarCrossedProduct.coe_ofIntegrable _ _).trans ?_)
  have h₁ := HaarCrossedProduct.coe_mapCoefficients (μ := μ)
    (inducedPull H X Z h).toHom.toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom (inducedPull H X Z h).toHom)
    (inducedPull H X Z h).equivariant (c.projection ℂ (-1/2))
  have h₂ : (c.projection ℂ (-1/2) : G → C₀(Z, ℂ)) =ᵐ[μ] c.coefficient ℂ (-1/2) :=
    HaarCrossedProduct.coe_ofIntegrable
      (α := zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Z) (A := ℂ))
      (c.coefficient ℂ (-1/2)) (c.integrable_coefficient ℂ _)
  filter_upwards [h₁, h₂] with g hg₁ hg₂
  refine Eq.trans ?_ (hg₁.trans (congrArg (inducedPull H X Z h).toHom hg₂)).symm
  refine Subtype.ext (BoundedContinuousFunction.ext fun x => ?_)
  change (modularFunction (g⁻¹ * x) : ℂ) • (∫ m : H, (spaceObj (G := H) ℂ X).alg.action m
      (moduleFunction H μ X Z h c (x * m) * star (moduleFunction H μ X Z h c (g⁻¹ * x * m))) ∂ν) =
    pullValue H X Z h (c.coefficient ℂ (-1/2) g) x
  have e (m : H) : (spaceObj (G := H) ℂ X).alg.action m
      (moduleFunction H μ X Z h c (x * m) * star (moduleFunction H μ X Z h c (g⁻¹ * x * m))) =
      moduleFunction H μ X Z h c x * star (moduleFunction H μ X Z h c (g⁻¹ * x)) := by
    change (show C₀(X, ℂ) from _) = (show C₀(X, ℂ) from _)
    refine ZeroAtInftyContinuousMap.ext fun z => ?_
    have k (w : G) : moduleWeight H μ X Z h c (w * (m : G)) (m⁻¹ • z) =
        moduleWeight H μ X Z h c w z := by
      unfold moduleWeight
      rw [map_mul, modularCharacter_subgroup μ H m, mul_one]
      congr 2
      refine congrArg c.function (Subtype.ext ?_)
      change (w * (m : G)) • (m : G)⁻¹ • (z : S) = w • (z : S)
      rw [mul_smul, smul_inv_smul]
    change (moduleWeight H μ X Z h c (x * (m : G)) (m⁻¹ • z) : ℂ) *
        star (moduleWeight H μ X Z h c (g⁻¹ * x * (m : G)) (m⁻¹ • z) : ℂ) =
      (moduleWeight H μ X Z h c x z : ℂ) * star (moduleWeight H μ X Z h c (g⁻¹ * x) z : ℂ)
    rw [k, k]
  rw [integral_congr_ae (ae_of_all _ e), integral_const, probReal_univ, one_smul]
  change (show C₀(X, ℂ) from _) = (show C₀(X, ℂ) from _)
  refine ZeroAtInftyContinuousMap.ext fun z => ?_
  change (modularFunction (g⁻¹ * x) : ℂ) * ((moduleWeight H μ X Z h c x z : ℂ) *
      star (moduleWeight H μ X Z h c (g⁻¹ * x) z : ℂ)) =
    c.coefficient ℂ (-1/2) g ⟨x • (z : S), h x z⟩
  rw [Complex.star_def, Complex.conj_ofReal, Cutoff.coefficient_apply, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, moduleWeight_kernel H μ X Z h c g x z]
  rfl

theorem adjoint_creation_comp_creation_moduleVector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : (spaceObj (G := H) ℂ X).alg.carrier →⋆ₙₐ[ℂ] (E →L[ℂ] E)) :
    (adjoint (creation μ H ν (spaceObj (G := H) ℂ X).alg.action π
          (moduleVector H μ X Z h c))).comp
        (creation μ H ν (spaceObj (G := H) ℂ X).alg.action π (moduleVector H μ X Z h c)) =
      baseIntegrated H ν (spaceObj (G := H) ℂ X).alg.action π
        ((unitCutoff H ν X).projection ℂ (-1/2)) := by
  rw [adjoint_creation_comp_creation, baseElement_pairing_moduleVector]

omit [ν.InnerRegular] in
theorem creation_comp_adjoint_creation_moduleVector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : (spaceObj (G := H) ℂ X).alg.carrier →⋆ₙₐ[ℂ] (E →L[ℂ] E)) :
    (creation μ H ν (spaceObj (G := H) ℂ X).alg.action π (moduleVector H μ X Z h c)).comp
        (adjoint (creation μ H ν (spaceObj (G := H) ℂ X).alg.action π
          (moduleVector H μ X Z h c))) =
      inducedIntegrated μ H (spaceObj (G := H) ℂ X).alg.action π
        (HaarCrossedProduct.mapCoefficients (μ := μ)
          (inducedPull H X Z h).toHom.toNonUnitalAlgHom
          (continuous_nonUnitalCStarHom (inducedPull H X Z h).toHom)
          (inducedPull H X Z h).equivariant (c.projection ℂ (-1/2))) := by
  rw [creation_comp_adjoint_creation, sectionKernel_moduleVector]

theorem exists_partialIsometry_moduleVector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : (spaceObj (G := H) ℂ X).alg.carrier →⋆ₙₐ[ℂ] (E →L[ℂ] E)) :
    ∃ v : Linking μ H ν (spaceObj (G := H) ℂ X).alg.action π,
      v * v = 0 ∧
      star v * v = baseCornerMap μ H ν (spaceObj (G := H) ℂ X).alg.action π
        ⟨baseIntegrated H ν (spaceObj (G := H) ℂ X).alg.action π
            ((unitCutoff H ν X).projection ℂ (-1/2)),
          baseIntegrated_mem H ν (spaceObj (G := H) ℂ X).alg.action π _⟩ ∧
      v * star v = inducedCornerMap μ H ν (spaceObj (G := H) ℂ X).alg.action π
        ⟨inducedIntegrated μ H (spaceObj (G := H) ℂ X).alg.action π
            (HaarCrossedProduct.mapCoefficients (μ := μ)
              (inducedPull H X Z h).toHom.toNonUnitalAlgHom
              (continuous_nonUnitalCStarHom (inducedPull H X Z h).toHom)
              (inducedPull H X Z h).equivariant (c.projection ℂ (-1/2))),
          inducedIntegrated_mem μ H (spaceObj (G := H) ℂ X).alg.action π _⟩ := by
  set β := (spaceObj (G := H) ℂ X).alg.action with hβ
  set x : Lp E 2 ν →L[ℂ] Lp E 2 μ := creation μ H ν β π (moduleVector H μ X Z h c) with hx
  refine ⟨vectorElement μ H ν β π ⟨x, creation_mem μ H ν β π (moduleVector H μ X Z h c)⟩,
    ?_, ?_, ?_⟩
  · refine Subtype.ext (ContinuousLinearMap.ext fun z => ?_)
    change rightInclusion _ _ (x (leftProjection _ _ (rightInclusion _ _
      (x (leftProjection _ _ z))))) = 0
    have k (y : Lp E 2 μ) : leftProjection (Lp E 2 ν) (Lp E 2 μ) (rightInclusion _ _ y) = 0 := rfl
    rw [k, map_zero, map_zero]
  all_goals
    have hstar : (star (vectorElement μ H ν β π
        ⟨x, creation_mem μ H ν β π (moduleVector H μ X Z h c)⟩)).val =
        (leftInclusion _ _).comp ((adjoint x).comp (rightProjection _ _)) := by
      change star ((rightInclusion _ _).comp (x.comp (leftProjection _ _))) = _
      rw [star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_leftProjection,
        adjoint_rightInclusion, ContinuousLinearMap.comp_assoc]
  · have k : (adjoint x).comp x = baseIntegrated H ν β π ((unitCutoff H ν X).projection ℂ (-1/2)) :=
      adjoint_creation_comp_creation_moduleVector H μ ν X Z h c π
    refine Subtype.ext ?_
    change (star (vectorElement μ H ν β π
        ⟨x, creation_mem μ H ν β π (moduleVector H μ X Z h c)⟩)).val.comp
        ((rightInclusion _ _).comp (x.comp (leftProjection _ _))) =
      (leftInclusion _ _).comp ((baseIntegrated H ν β π
        ((unitCutoff H ν X).projection ℂ (-1/2))).comp (leftProjection _ _))
    rw [hstar, ← k]
    exact ContinuousLinearMap.ext fun z => rfl
  · have k := creation_comp_adjoint_creation_moduleVector H μ ν X Z h c π
    refine Subtype.ext ?_
    change ((rightInclusion _ _).comp (x.comp (leftProjection _ _))).comp
        (star (vectorElement μ H ν β π
          ⟨x, creation_mem μ H ν β π (moduleVector H μ X Z h c)⟩)).val =
      (rightInclusion _ _).comp ((inducedIntegrated μ H β π
        (HaarCrossedProduct.mapCoefficients (μ := μ)
          (inducedPull H X Z h).toHom.toNonUnitalAlgHom
          (continuous_nonUnitalCStarHom (inducedPull H X Z h).toHom)
          (inducedPull H X Z h).equivariant (c.projection ℂ (-1/2)))).comp (rightProjection _ _))
    rw [hstar, ← k]
    exact ContinuousLinearMap.ext fun z => rfl

end Bost.Simplicial
