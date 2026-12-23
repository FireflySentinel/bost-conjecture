module

public import Bost.Criterion.Haar.GreenOperators
public import Bost.LocallyCompact.HaarRegularNormIndependence
public import Bost.LocallyCompact.HaarReducedRegularComparison

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace CStarAlgebra

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G)

variable {D : Type u} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : D →⋆ₙₐ[ℂ] (H →L[ℂ] H))

def rightTranslation (x : G) (h : Lp H 2 μ) : G → H :=
  fun s => (Real.sqrt (modularCharacter x : ℝ) : ℂ) • h (s * x⁻¹)

omit [T2Space G] [SecondCountableTopology G] in
theorem rightTranslation_quasiMeasurePreserving (x : G) :
    QuasiMeasurePreserving (fun s : G => s * x⁻¹) μ μ := by
  refine ⟨measurable_mul_const _, ?_⟩
  rw [map_right_mul_eq_modularCharacterFun_smul μ x⁻¹]
  exact Measure.smul_absolutelyContinuous

omit [T2Space G] [SecondCountableTopology G] [CompleteSpace H] in
theorem eLpNorm_rightTranslation (x : G) (h : Lp H 2 μ) :
    eLpNorm (rightTranslation μ x h) 2 μ = eLpNorm h 2 μ := by
  have hm : AEStronglyMeasurable (fun s : G => h (s * x⁻¹)) μ :=
    (Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving
      (rightTranslation_quasiMeasurePreserving μ x)
  have he : Measure.map (fun s : G => s * x⁻¹) μ = (modularCharacter x⁻¹ : ℝ≥0∞) • μ :=
    map_right_mul_eq_modularCharacterFun_smul μ x⁻¹
  have h₁ : eLpNorm (fun s : G => h (s * x⁻¹)) 2 μ =
      eLpNorm h 2 ((modularCharacter x⁻¹ : ℝ≥0∞) • μ) := by
    rw [← he]
    refine (eLpNorm_map_measure ?_ (measurable_mul_const _).aemeasurable).symm
    rw [he]
    exact (Lp.aestronglyMeasurable h).smul_measure _
  have h₂ : (modularCharacter x : ℝ) * (modularCharacter x⁻¹ : ℝ) = 1 := by
    rw [← NNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, NNReal.coe_one]
  change eLpNorm ((Real.sqrt (modularCharacter x : ℝ) : ℂ) • fun s : G => h (s * x⁻¹)) 2 μ = _
  rw [eLpNorm_const_smul, h₁, eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top,
    smul_eq_mul, ← mul_assoc]
  refine (congrArg (· * eLpNorm h 2 μ) ?_).trans (one_mul _)
  have h₃ : (2 : ℝ≥0∞)⁻¹.toReal = 2⁻¹ := by norm_num
  have h₄ : ‖(Real.sqrt (modularCharacter x : ℝ) : ℂ)‖ₑ =
      ENNReal.ofReal (Real.sqrt (modularCharacter x : ℝ)) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h₅ : (modularCharacter x⁻¹ : ℝ≥0∞) = ENNReal.ofReal (modularCharacter x⁻¹ : ℝ) :=
    (ENNReal.ofReal_coe_nnreal).symm
  rw [show (1 / (2 : ℝ≥0∞)).toReal = 2⁻¹ by norm_num, h₄, h₅,
    ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) (by norm_num),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (NNReal.coe_nonneg _), h₂, Real.sqrt_one, ENNReal.ofReal_one]
  exact Lp.aestronglyMeasurable h

omit [T2Space G] [SecondCountableTopology G] [CompleteSpace H] in
theorem memLp_rightTranslation (x : G) (h : Lp H 2 μ) : MemLp (rightTranslation μ x h) 2 μ := by
  rw [memLp_iff, eLpNorm_rightTranslation]
  exact Lp.eLpNorm_lt_top h

def rightTranslationLinear (x : G) : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ where
  toFun h := (memLp_rightTranslation μ x h).toLp _
  map_add' a b := by
    rw [← MemLp.toLp_add (memLp_rightTranslation μ x a) (memLp_rightTranslation μ x b)]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(rightTranslation_quasiMeasurePreserving μ x).ae (Lp.coeFn_add a b)] with s hs
    change (Real.sqrt (modularCharacter x : ℝ) : ℂ) • (a + b : Lp H 2 μ) (s * x⁻¹) =
      (Real.sqrt (modularCharacter x : ℝ) : ℂ) • a (s * x⁻¹) +
        (Real.sqrt (modularCharacter x : ℝ) : ℂ) • b (s * x⁻¹)
    rw [hs, Pi.add_apply, smul_add]
  map_smul' c a := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_rightTranslation μ x a)]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(rightTranslation_quasiMeasurePreserving μ x).ae (Lp.coeFn_smul c a)] with s hs
    change (Real.sqrt (modularCharacter x : ℝ) : ℂ) • (c • a : Lp H 2 μ) (s * x⁻¹) =
      c • ((Real.sqrt (modularCharacter x : ℝ) : ℂ) • a (s * x⁻¹))
    rw [hs, Pi.smul_apply, smul_comm]

def rightTranslationIsometry (x : G) : Lp H 2 μ →ₗᵢ[ℂ] Lp H 2 μ where
  toLinearMap := rightTranslationLinear μ x
  norm_map' h := by
    change ‖(memLp_rightTranslation μ x h).toLp _‖ = ‖h‖
    rw [Lp.norm_toLp, eLpNorm_rightTranslation]
    rfl

omit [T2Space G] [SecondCountableTopology G] [CompleteSpace H] in
theorem rightTranslationIsometry_ae (x : G) (h : Lp H 2 μ) :
    (rightTranslationIsometry μ x h : G → H) =ᵐ[μ] rightTranslation μ x h :=
  (memLp_rightTranslation μ x h).coeFn_toLp

omit [T2Space G] [SecondCountableTopology G] [CompleteSpace H] in
theorem rightTranslationIsometry_surjective (x : G) :
    Surjective (rightTranslationIsometry (H := H) μ x) := by
  intro h
  refine ⟨rightTranslationIsometry μ x⁻¹ h, Lp.ext ?_⟩
  filter_upwards [rightTranslationIsometry_ae μ x (rightTranslationIsometry μ x⁻¹ h),
    (rightTranslation_quasiMeasurePreserving μ x).ae (rightTranslationIsometry_ae μ x⁻¹ h)]
    with s h₁ h₂
  have h₃ : (Real.sqrt (modularCharacter x : ℝ) : ℂ) *
      (Real.sqrt (modularCharacter x⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (NNReal.coe_nonneg _), ← NNReal.coe_mul, ← map_mul,
      mul_inv_cancel, map_one, NNReal.coe_one, Real.sqrt_one, Complex.ofReal_one]
  rw [h₁]
  change (Real.sqrt (modularCharacter x : ℝ) : ℂ) •
    (rightTranslationIsometry μ x⁻¹ h : G → H) (s * x⁻¹) = h s
  rw [h₂]
  change (Real.sqrt (modularCharacter x : ℝ) : ℂ) •
    (Real.sqrt (modularCharacter x⁻¹ : ℝ) : ℂ) • h (s * x⁻¹ * x⁻¹⁻¹) = h s
  rw [inv_inv, inv_mul_cancel_right, smul_smul, h₃, one_smul]

theorem rightTranslation_integrated (x : G)
    (f : HaarCrossedProduct (inducedAction L β) μ) (h : Lp H 2 μ) :
    rightTranslationIsometry μ x
        ((haarRegularCovariant (inducedAction L β) μ (pointRepresentation L β π x).toNonUnitalAlgHom
          (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π x))).integratedHaarAlgHom μ
            f h) =
      inducedIntegrated μ L β π f (rightTranslationIsometry μ x h) := by
  set P := haarRegularCovariant (inducedAction L β) μ (pointRepresentation L β π x).toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π x)) with hP
  change (rightTranslationIsometry μ x).toContinuousLinearMap
      (∫ g, P.homogeneous g (f g) h ∂μ) =
    ∫ g, (inducedCovariant μ L β π).homogeneous g (f g) (rightTranslationIsometry μ x h) ∂μ
  rw [← (rightTranslationIsometry μ x).toContinuousLinearMap.integral_comp_comm
    (P.integrable_homogeneous_apply μ f.integrable h)]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  refine Lp.ext ?_
  change (rightTranslationIsometry μ x (haarRegularDiagonal (inducedAction L β) μ
      (pointRepresentation L β π x).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π x)) (f g)
      (haarRegularShift (𝕜 := ℂ) μ g h)) : G → H) =ᵐ[μ]
    (haarRegularDiagonal (inducedAction L β) μ (pointRepresentation L β π 1).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π 1)) (f g)
      (haarRegularShift (𝕜 := ℂ) μ g (rightTranslationIsometry μ x h)) : G → H)
  filter_upwards [rightTranslationIsometry_ae μ x (haarRegularDiagonal (inducedAction L β) μ
      (pointRepresentation L β π x).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π x)) (f g)
      (haarRegularShift (𝕜 := ℂ) μ g h)),
    (rightTranslation_quasiMeasurePreserving μ x).ae (haarRegularDiagonal_ae (inducedAction L β) μ
      (pointRepresentation L β π x).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π x)) (f g)
      (haarRegularShift (𝕜 := ℂ) μ g h)),
    (rightTranslation_quasiMeasurePreserving μ x).ae (haarRegularShift_ae (𝕜 := ℂ) μ g h),
    haarRegularDiagonal_ae (inducedAction L β) μ (pointRepresentation L β π 1).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π 1)) (f g)
      (haarRegularShift (𝕜 := ℂ) μ g (rightTranslationIsometry μ x h)),
    haarRegularShift_ae (𝕜 := ℂ) μ g (rightTranslationIsometry μ x h),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae
      (rightTranslationIsometry_ae μ x h)] with s h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₄, h₅, h₆]
  change (Real.sqrt (modularCharacter x : ℝ) : ℂ) • (haarRegularDiagonal (inducedAction L β) μ
      (pointRepresentation L β π x).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π x)) (f g)
      (haarRegularShift (𝕜 := ℂ) μ g h) : G → H) (s * x⁻¹) = _
  rw [h₂, h₃]
  change (Real.sqrt (modularCharacter x : ℝ) : ℂ) •
      π (((inducedAction L β (s * x⁻¹)⁻¹ (f g)).val : G →ᵇ D) x) (h (g⁻¹ * (s * x⁻¹))) =
    π (((inducedAction L β s⁻¹ (f g)).val : G →ᵇ D) 1)
      ((Real.sqrt (modularCharacter x : ℝ) : ℂ) • h (g⁻¹ * s * x⁻¹))
  have e₁ : ((inducedAction L β (s * x⁻¹)⁻¹ (f g)).val : G →ᵇ D) x =
      ((f g).val : G →ᵇ D) s := by
    rw [inducedAction_apply, inv_inv, inv_mul_cancel_right]
  have e₂ : ((inducedAction L β s⁻¹ (f g)).val : G →ᵇ D) 1 = ((f g).val : G →ᵇ D) s := by
    rw [inducedAction_apply, inv_inv, mul_one]
  rw [e₁, e₂, map_smul, mul_assoc]

theorem norm_pointIntegrated_le (x : G) (f : HaarCrossedProduct (inducedAction L β) μ) :
    ‖(haarRegularCovariant (inducedAction L β) μ (pointRepresentation L β π x).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π x))).integratedHaarAlgHom μ f‖ ≤
      ‖inducedIntegrated μ L β π f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  rw [← (rightTranslationIsometry μ x).norm_map, rightTranslation_integrated μ L β π x f h]
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  rw [(rightTranslationIsometry μ x).norm_map]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem norm_cStarMatrix_induced_le {I : Type*} [Fintype I] [DecidableEq I] [PartialOrder D]
    [StarOrderedRing D] [PartialOrder (Induced L β)] [StarOrderedRing (Induced L β)]
    (M : CStarMatrix I I (Induced L β)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : G, ‖CStarMatrix.mapₙₐ (evaluation L β x) M‖ ≤ c) : ‖M‖ ≤ c := by
  have hcont : Continuous fun x : G => CStarMatrix.mapₙₐ (evaluation L β x) M := by
    have he : (fun x : G => CStarMatrix.mapₙₐ (evaluation L β x) M) =
        fun x => CStarMatrix.ofMatrix (fun i j => ((M i j).val : G →ᵇ D) x) := rfl
    rw [he]
    refine (CStarMatrix.ofMatrixL (m := I) (n := I) (A := D)).continuous.comp ?_
    exact continuous_pi fun i => continuous_pi fun j => ((M i j).val : G →ᵇ D).continuous
  let Θ : CStarMatrix I I (Induced L β) →⋆ₙₐ[ℂ] (G →ᵇ CStarMatrix I I D) :=
    { toFun := fun N => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => CStarMatrix.mapₙₐ (evaluation L β x) N)
        (by
          have he : (fun x : G => CStarMatrix.mapₙₐ (evaluation L β x) N) =
              fun x => CStarMatrix.ofMatrix (fun i j => ((N i j).val : G →ᵇ D) x) := rfl
          rw [he]
          refine (CStarMatrix.ofMatrixL (m := I) (n := I) (A := D)).continuous.comp ?_
          exact continuous_pi fun i => continuous_pi fun j => ((N i j).val : G →ᵇ D).continuous)
        ‖N‖ fun x => NonUnitalStarAlgHom.norm_apply_le (CStarMatrix.mapₙₐ (evaluation L β x)) N
      map_smul' := fun r N => BoundedContinuousFunction.ext fun x =>
        map_smul (CStarMatrix.mapₙₐ (evaluation L β x)) r N
      map_zero' := BoundedContinuousFunction.ext fun x =>
        map_zero (CStarMatrix.mapₙₐ (evaluation L β x))
      map_add' := fun N N' => BoundedContinuousFunction.ext fun x =>
        map_add (CStarMatrix.mapₙₐ (evaluation L β x)) N N'
      map_mul' := fun N N' => BoundedContinuousFunction.ext fun x =>
        map_mul (CStarMatrix.mapₙₐ (evaluation L β x)) N N'
      map_star' := fun N => BoundedContinuousFunction.ext fun x =>
        map_star (CStarMatrix.mapₙₐ (evaluation L β x)) N }
  have hΘ : Injective Θ := by
    intro N N' hN
    refine CStarMatrix.ext fun i j => Subtype.ext (BoundedContinuousFunction.ext fun x => ?_)
    exact congrArg (fun F : G →ᵇ CStarMatrix I I D => F x i j) hN
  rw [← NonUnitalStarAlgHom.norm_map Θ hΘ M]
  exact (BoundedContinuousFunction.norm_le hc).mpr h

theorem norm_inducedIntegrated_eq (hπ : Injective π)
    (f : HaarCrossedProduct (inducedAction L β) μ) :
    ‖universalRegularHaarComparison (inducedAction L β) μ f‖ = ‖inducedIntegrated μ L β π f‖ := by
  let : PartialOrder D := CStarAlgebra.spectralOrder D
  let : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
  let : PartialOrder (Induced L β) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (Induced L β) := CStarAlgebra.spectralOrderedRing _
  refine le_antisymm ?_ ?_
  · refine norm_haarRegular_le_of_cellMatrices (inducedAction L β) μ
      (faithfulCoefficientRepresentation (Induced L β)) (show Lp (Induced L β) 1 μ from f) _
      (norm_nonneg _) fun I _ _ S hS hfin hdisj => ?_
    refine norm_cStarMatrix_induced_le L β _ (norm_nonneg _) fun x => ?_
    have hmat : ‖CStarMatrix.mapₙₐ (evaluation L β x) (haarRegularCellMatrix (inducedAction L β) μ S
          (show Lp (Induced L β) 1 μ from f))‖ =
        ‖CStarMatrix.mapₙₐ (pointRepresentation L β π x) (haarRegularCellMatrix (inducedAction L β) μ
          S (show Lp (Induced L β) 1 μ from f))‖ := by
      have hinj : Injective (CStarMatrix.mapₙₐ (n := I) π) := fun N N' hN =>
        CStarMatrix.ext fun i j => hπ (congrArg (fun F : CStarMatrix I I (H →L[ℂ] H) => F i j) hN)
      exact (NonUnitalStarAlgHom.norm_map (CStarMatrix.mapₙₐ π) hinj _).symm
    rw [hmat]
    exact (norm_haarRegularFiniteCompression_le (inducedAction L β) μ (pointRepresentation L β π x)
      S hS hfin hdisj (show Lp (Induced L β) 1 μ from f)).trans
      (norm_pointIntegrated_le μ L β π x f)
  · exact norm_haarRegular_le_of_faithful (inducedAction L β) μ (pointRepresentation L β π 1)
      (faithfulCoefficientRepresentation (Induced L β))
      (faithfulCoefficientRepresentation_injective (Induced L β))
      (show Lp (Induced L β) 1 μ from f)

end Bost.Criterion.Haar.Green
