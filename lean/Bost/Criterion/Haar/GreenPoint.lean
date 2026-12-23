module

public import Bost.Criterion.Haar.GreenIso
public import Bost.Criterion.Haar.GreenIdempotentPath

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function
  TopologicalSpace
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace CStarAlgebra
  Topology ZeroAtInfty

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

theorem reducedComparison_hom_apply {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [SecondCountableTopology Γ] [LocallyCompactSpace Γ] [T2Space Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (X : Obj.{u} ℂ Γ) (a : GAlgebra.Crossed μ X.alg) :
    (reducedComparison μ X).hom a = universalRegularHaarComparison X.alg.action μ a := by
  obtain ⟨A, rfl⟩ : ∃ A, canonicalObj A = X := ⟨X, canonicalObj_eq X⟩
  rw [reducedComparison_canonical]
  rfl

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [hL : IsClosed (L : Set G)] [CompactSpace L]

local instance pointCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance pointLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

local notation "Q" => CompactInducedOrbit.{u,v} L

local instance pointOrbitContinuousSMul : ContinuousSMul G Q where
  continuous_smul := Homeomorph.ulift.symm.continuous.comp
    (continuous_fst.smul (Homeomorph.ulift.continuous.comp continuous_snd))

local instance pointOrbitT2Space : T2Space Q :=
  (Homeomorph.ulift.symm : (G ⧸ L) ≃ₜ Q).t2Space

local instance pointOrbitLocallyCompactSpace : LocallyCompactSpace Q :=
  (Homeomorph.ulift : Q ≃ₜ (G ⧸ L)).locallyCompactSpace_iff.mpr inferInstance

local instance pointOrbitSecondCountableTopology : SecondCountableTopology Q :=
  (Homeomorph.ulift : Q ≃ₜ (G ⧸ L)).secondCountableTopology

local instance pointOrbitProperSMul : ProperSMul G Q :=
  orbitProperSMul L (isCompact_subgroupSet L)

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

local notation "W" => compactInducedOrbitStage.{u,v} L
local notation "B" => ScalarIndex.scalarObj.{max u v,v} ℂ L
local notation "β" => Obj.alg B |> GAlgebra.action
local notation "π" => faithfulCoefficientRepresentation (GAlgebra.carrier (Obj.alg B))

theorem greenNatIso_point :
    (greenNatIso μ L ν).hom.app (ScalarIndex.scalarObj.{max u v, v} ℂ L)
      ((lift.{max u v, v} (𝕜 := ℂ) ν 0).map
        (ofHom (compactPointEval.{max u v, v} (𝕜 := ℂ) (G := L)))
        (point ν ℂ (compactPointStage.{max u v} (G := L)))) =
    (reducedLift.{max u v, v} μ 0).map (ofHom (compactInducedOrbitHom.{u, v} L))
      ((reducedComparisonNat.{max u v, v} μ 0).app (spaceObj ℂ W) (point μ ℂ W)) := by
  obtain ⟨cw⟩ := (compactInducedOrbitStage.{u,v} L).exists_cutoff μ
  set e := compactScalarHaarIdempotent.{max u v, v} (𝕜 := ℂ) ν with he
  set p := cw.projection ℂ (-1/2) with hp
  set c := compactInducedOrbitHom.{u,v} L with hc
  have hee : e * e = e := compactScalarHaarIdempotent_sq ν
  have hpp : p * p = p := cw.projection_idempotent ℂ (-1/2)
  have hcp : crossed μ c p * crossed μ c p = crossed μ c p := by rw [← map_mul, hpp]
  let : NonUnitalCStarAlgebra (baseAlgebra L ν β π) :=
    closedSubalgebraCStar _ (isClosed_baseAlgebra L ν β π)
  let : NonUnitalCStarAlgebra (inducedAlgebra μ L β π) :=
    closedSubalgebraCStar _ (isClosed_inducedAlgebra μ L β π)
  let : NonUnitalCStarAlgebra (Linking μ L ν β π) :=
    closedSubalgebraCStar _ (isClosed_linkingAlgebra μ L ν β π)
  let : NonUnitalCStarAlgebra (UniversalReducedHaarCrossedProduct (inducedAction L β) μ) :=
    universalReducedHaarCStarAlgebra (inducedAction L β) μ
  let : SeparableSpace (GAlgebra.carrier (Obj.alg B)) := (B).admissible.2.2
  let : SeparableSpace (Induced L β) := ((B).ind L).admissible.2.2
  let : SeparableSpace (Linking μ L ν β π) := separableSpace_linking μ L ν β π
  set q : baseAlgebra L ν β π := universalRegularHaarComparison β ν e with hq
  set p' : UniversalReducedHaarCrossedProduct (inducedAction L β) μ :=
    universalRegularHaarComparison (inducedAction L β) μ (crossed μ c p) with hp'
  set r : inducedAlgebra μ L β π := (inducedModel μ L B).toLinearIsometryEquiv p' with hr
  have hqq : q * q = q := (map_mul (universalRegularHaarComparison β ν) e e).symm.trans
    (congrArg (universalRegularHaarComparison β ν) hee)
  have hp'p' : p' * p' = p' :=
    (map_mul (universalRegularHaarComparison (inducedAction L β) μ) _ _).symm.trans
      (congrArg (universalRegularHaarComparison (inducedAction L β) μ) hcp)
  have hrr : r * r = r := ((inducedModel μ L B).map_mul p' p').symm.trans
    (congrArg (inducedModel μ L B).toLinearIsometryEquiv hp'p')
  have hrval : r.val = inducedIntegrated μ L β π (crossed μ c p) :=
    inducedModel_apply μ L B (crossed μ c p)
  have hL₁ : (lift.{max u v, v} (𝕜 := ℂ) ν 0).map
        (ofHom (compactPointEval.{max u v, v} (𝕜 := ℂ) (G := L)))
        (point ν ℂ (compactPointStage.{max u v} (G := L))) =
      idealIdempotentKZero (𝕜 := ℂ) e hee := compactPointEval_cutoff ν
  have hL₂ : (reducedComparisonNat.{max u v, v} ν 0).app B (idealIdempotentKZero (𝕜 := ℂ) e hee) =
      idealIdempotentKZero (𝕜 := ℂ) q hqq :=
    map_idealIdempotentKZero_eq (reducedComparison ν B).hom (reducedComparison ν B).continuous
      e hee q hqq (reducedComparison_hom_apply ν B e)
  have hR₁ : point μ ℂ W = idealIdempotentKZero (𝕜 := ℂ) p hpp :=
    (compactInducedOrbitStage.{u,v} L).cutoffClass_eq ℂ cw (-1/2)
  have hR₂ : (lift.{max u v, v} (𝕜 := ℂ) μ 0).map (ofHom c) (point μ ℂ W) =
      idealIdempotentKZero (𝕜 := ℂ) (crossed μ c p) hcp := by
    rw [hR₁, lift_hom]
    exact map_idealIdempotentKZero_eq (crossed μ c) (continuous_crossed μ c) p hpp _ hcp rfl
  have hR₃ : (reducedComparisonNat.{max u v, v} μ 0).app ((B).ind L)
        (idealIdempotentKZero (𝕜 := ℂ) (crossed μ c p) hcp) =
      idealIdempotentKZero (𝕜 := ℂ) p' hp'p' :=
    map_idealIdempotentKZero_eq (reducedComparison μ ((B).ind L)).hom
      (reducedComparison μ ((B).ind L)).continuous (crossed μ c p) hcp p' hp'p'
      (reducedComparison_hom_apply μ ((B).ind L) (crossed μ c p))
  have hR : (reducedLift.{max u v, v} μ 0).map (ofHom c)
        ((reducedComparisonNat.{max u v, v} μ 0).app (spaceObj ℂ W) (point μ ℂ W)) =
      idealIdempotentKZero (𝕜 := ℂ) p' hp'p' := by
    have h : (reducedComparisonNat.{max u v, v} μ 0).app ((B).ind L)
          ((lift.{max u v, v} (𝕜 := ℂ) μ 0).map (ofHom c) (point μ ℂ W)) =
        (reducedLift.{max u v, v} μ 0).map (ofHom c)
          ((reducedComparisonNat.{max u v, v} μ 0).app (spaceObj ℂ W) (point μ ℂ W)) :=
      DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        ((reducedComparisonNat.{max u v, v} μ 0).naturality (ofHom c))) (point μ ℂ W)
    rw [← h, hR₂, hR₃]
  rw [greenNatIso_app, greenEquiv_apply, hR, hL₁, hL₂, greenK_eq_iff]
  have hbase : baseK μ L ν B (idealIdempotentKZero (𝕜 := ℂ) q hqq) =
      idealIdempotentKZero (𝕜 := ℂ) (baseCornerMap μ L ν β π q)
        (by rw [← map_mul, hqq]) :=
    map_idealIdempotentKZero_eq (baseCornerMap μ L ν β π).toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom (baseCornerMap μ L ν β π)) q hqq _ _ rfl
  have hmodel : modelK μ L B (idealIdempotentKZero (𝕜 := ℂ) p' hp'p') =
      idealIdempotentKZero (𝕜 := ℂ) r hrr :=
    map_idealIdempotentKZero_eq (isometricStarForward (inducedModel μ L B))
      (continuous_isometricStarForward (inducedModel μ L B)) p' hp'p' r hrr rfl
  have hind : inducedK μ L ν B (idealIdempotentKZero (𝕜 := ℂ) r hrr) =
      idealIdempotentKZero (𝕜 := ℂ) (inducedCornerMap μ L ν β π r)
        (by rw [← map_mul, hrr]) :=
    map_idealIdempotentKZero_eq (inducedCornerMap μ L ν β π).toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom (inducedCornerMap μ L ν β π)) r hrr _ _ rfl
  rw [hbase, hmodel, hind]
  have hC := isCompact_subgroupSet L
  set w : G → ℝ := fun x => Real.sqrt (modularCharacter x : ℝ) *
    compactInducedCutoffVector L μ cw x with hw
  have hwc : Continuous w := (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp
    (continuous_modularCharacter μ))).mul (compactInducedCutoffVector_continuous L μ cw)
  have hws : HasCompactSupport w :=
    (compactInducedCutoffVector_hasCompactSupport L μ cw hC).mul_left
  have hwL (x : G) (m : L) : w (x * m) = w x := by
    change Real.sqrt (modularCharacter (x * m) : ℝ) * compactInducedCutoffVector L μ cw (x * m) =
      Real.sqrt (modularCharacter x : ℝ) * compactInducedCutoffVector L μ cw x
    rw [map_mul, modularCharacter_subgroup μ L m, mul_one, compactInducedCutoffVector_right]
  let ξ : C_c(G, GAlgebra.carrier (Obj.alg B)) :=
    { toFun := fun x => (w x : ℂ) • ULift.up (1 : ℂ)
      continuous_toFun := (Complex.continuous_ofReal.comp hwc).smul continuous_const
      hasCompactSupport' := (hws.comp_left Complex.ofReal_zero).smul_right }
  have hone : (ULift.up (1 : ℂ) : ULift.{max u v} ℂ) * ULift.up 1 = ULift.up 1 :=
    ULift.down_injective (one_mul (1 : ℂ))
  have hstar : star (ULift.up (1 : ℂ) : ULift.{max u v} ℂ) = ULift.up 1 :=
    ULift.down_injective (star_one ℂ)
  have hξ (x y : G) : star (ξ x) * ξ y = ((w x * w y : ℝ) : ℂ) • ULift.up (1 : ℂ) := by
    change star ((w x : ℂ) • ULift.up (1 : ℂ)) * ((w y : ℂ) • ULift.up (1 : ℂ)) = _
    refine ULift.down_injective ?_
    change star ((w x : ℂ) * 1) * ((w y : ℂ) * 1) = ((w x * w y : ℝ) : ℂ) * 1
    rw [mul_one, mul_one, mul_one, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  have hξ' (x y : G) : ξ x * star (ξ y) = ((w x * w y : ℝ) : ℂ) • ULift.up (1 : ℂ) := by
    refine ULift.down_injective ?_
    change ((w x : ℂ) * 1) * star ((w y : ℂ) * 1) = ((w x * w y : ℝ) : ℂ) * 1
    rw [mul_one, mul_one, mul_one, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  have hw2 : ∫ x, w x * w x ∂μ = 1 := by
    have h := compactInducedCutoffVector_integral L μ cw
    rw [Measure.inv_def, map_inv_eq_withDensity_modular μ] at h
    refine (Eq.trans ?_ (integral_withDensity_eq_integral_smul
      (continuous_modularCharacter μ).measurable
      (fun g => compactInducedCutoffVector L μ cw g ^ 2)).symm).trans h
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change w x * w x = (modularCharacter x : ℝ) * compactInducedCutoffVector L μ cw x ^ 2
    change (Real.sqrt (modularCharacter x : ℝ) * compactInducedCutoffVector L μ cw x) *
      (Real.sqrt (modularCharacter x : ℝ) * compactInducedCutoffVector L μ cw x) = _
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (NNReal.coe_nonneg _), pow_two]
  have hpair : baseElement L ν β (pairing μ L β ξ ξ) = e := by
    refine HaarCrossedProduct.ext ((HaarCrossedProduct.coe_ofIntegrable _ _).trans
      (Filter.EventuallyEq.trans (ae_of_all _ fun l => ?_)
        (compactHaarClass_ae β ν (ContinuousMap.const L (ULift.up (1 : ℂ)))).symm))
    change ∫ x, star (ξ x) * ξ (x * l) ∂μ = ULift.up (1 : ℂ)
    have h : (fun x => star (ξ x) * ξ (x * l)) =
        fun x => ((w x * w x : ℝ) : ℂ) • ULift.up (1 : ℂ) := by
      funext x
      rw [hξ, hwL]
    rw [h, integral_smul_const, integral_complex_ofReal, hw2, Complex.ofReal_one, one_smul]
  have hkernel : inducedElement μ L β (sectionKernel μ (average (L := L) ν β (outerKernel ξ ξ))) =
      crossed μ c p := by
    refine HaarCrossedProduct.ext ((HaarCrossedProduct.coe_ofIntegrable _ _).trans ?_)
    have h₁ := HaarCrossedProduct.coe_mapCoefficients (μ := μ) c.toHom.toNonUnitalAlgHom
      (continuous c) c.equivariant p
    have h₂ : (p : G → C₀(W, ℂ)) =ᵐ[μ] cw.coefficient ℂ (-1/2) :=
      HaarCrossedProduct.coe_ofIntegrable (α := zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := W) (A := ℂ))
        (cw.coefficient ℂ (-1/2)) (cw.integrable_coefficient ℂ _)
    filter_upwards [h₁, h₂] with g hg₁ hg₂
    refine Eq.trans ?_ (hg₁.trans (congrArg c.toHom hg₂)).symm
    refine Subtype.ext (BoundedContinuousFunction.ext fun x => ?_)
    change (modularFunction (g⁻¹ * x) : ℂ) • (∫ m : L, ξ (x * m) * star (ξ (g⁻¹ * x * m)) ∂ν) =
      ULift.up (cw.coefficient ℂ (-1/2) g (compactInducedOrbitPoint L x))
    have h : (fun m : L => ξ (x * m) * star (ξ (g⁻¹ * x * m))) =
        fun _ => ((w x * w (g⁻¹ * x) : ℝ) : ℂ) • ULift.up (1 : ℂ) := by
      funext m
      rw [hξ', hwL, hwL]
    rw [h, integral_const, probReal_univ, one_smul]
    refine ULift.down_injective ?_
    change (modularFunction (g⁻¹ * x) : ℂ) * (((w x * w (g⁻¹ * x) : ℝ) : ℂ) * 1) =
      cw.coefficient ℂ (-1/2) g (compactInducedOrbitPoint L x)
    rw [mul_one, Cutoff.coefficient_apply, ← Complex.ofReal_mul]
    change ((modularFunction (g⁻¹ * x) * (w x * w (g⁻¹ * x)) : ℝ) : ℂ) =
      ((modularPower (-1/2) g * cutoffCoefficient cw.function g (compactInducedOrbitPoint L x) : ℝ) : ℂ)
    congr 1
    rw [cutoffCoefficient, compactInducedOrbitPoint_smul,
      Real.sqrt_mul (cw.nonneg _)]
    change modularFunction (g⁻¹ * x) *
      ((Real.sqrt (modularCharacter x : ℝ) * compactInducedCutoffVector L μ cw x) *
        (Real.sqrt (modularCharacter (g⁻¹ * x) : ℝ) * compactInducedCutoffVector L μ cw (g⁻¹ * x))) =
      modularPower (-1/2) g *
        (compactInducedCutoffVector L μ cw x * compactInducedCutoffVector L μ cw (g⁻¹ * x))
    set y := g⁻¹ * x with hy
    set a : ℝ := (modularCharacter x : ℝ) with ha
    set b : ℝ := (modularCharacter y : ℝ) with hb
    have hpos (z : G) : (0 : ℝ) < (modularCharacter z : ℝ) := by
      have h : (modularCharacter z : ℝ) * (modularCharacter z⁻¹ : ℝ) = 1 := by
        rw [← NNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, NNReal.coe_one]
      exact lt_of_le_of_ne (NNReal.coe_nonneg _) fun h0 => by
        rw [← h0, zero_mul] at h
        exact zero_ne_one h
    have ha0 : 0 < a := hpos x
    have hb0 : 0 < b := hpos y
    have hinv (z : G) : (modularCharacter z⁻¹ : ℝ) = (modularCharacter z : ℝ)⁻¹ := by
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
    have hbb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb0.le
    field_simp
    rw [Real.sq_sqrt hb0.le]
  set x : Lp (faithfulCoefficientHilbert (GAlgebra.carrier (Obj.alg B))).Carrier 2 ν →L[ℂ]
    Lp (faithfulCoefficientHilbert (GAlgebra.carrier (Obj.alg B))).Carrier 2 μ :=
    creation μ L ν β π ξ with hx
  set vv := vectorElement μ L ν β π ⟨x, creation_mem μ L ν β π ξ⟩ with hvv
  have hv0 : vv * vv = 0 := by
    refine Subtype.ext (ContinuousLinearMap.ext fun z => ?_)
    change rightInclusion _ _ (x (leftProjection _ _ (rightInclusion _ _
      (x (leftProjection _ _ z))))) = 0
    have h (y : Lp (faithfulCoefficientHilbert (GAlgebra.carrier (Obj.alg B))).Carrier 2 μ) :
        leftProjection (Lp (faithfulCoefficientHilbert (GAlgebra.carrier (Obj.alg B))).Carrier 2 ν)
          (Lp (faithfulCoefficientHilbert (GAlgebra.carrier (Obj.alg B))).Carrier 2 μ)
          (rightInclusion _ _ y) = 0 := rfl
    rw [h, map_zero, map_zero]
  have hstarv : (star vv).val = (leftInclusion _ _).comp ((adjoint x).comp (rightProjection _ _)) := by
    change star ((rightInclusion _ _).comp (x.comp (leftProjection _ _))) = _
    rw [star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_leftProjection,
      adjoint_rightInclusion, ContinuousLinearMap.comp_assoc]
  have hv1 : star vv * vv = baseCornerMap μ L ν β π q := by
    refine Subtype.ext ?_
    have h : (adjoint x).comp x = q.val := by
      rw [hx, adjoint_creation_comp_creation, hpair]
      rfl
    change (star vv).val * vv.val = (leftInclusion _ _).comp (q.val.comp (leftProjection _ _))
    rw [hstarv, ← h]
    refine ContinuousLinearMap.ext fun z => ?_
    rfl
  have hv2 : vv * star vv = inducedCornerMap μ L ν β π r := by
    refine Subtype.ext ?_
    have h : x.comp (adjoint x) = r.val := by
      rw [hx, creation_comp_adjoint_creation, hkernel, hrval]
    change vv.val * (star vv).val = (rightInclusion _ _).comp (r.val.comp (rightProjection _ _))
    rw [hstarv, ← h]
    refine ContinuousLinearMap.ext fun z => ?_
    rfl
  exact idempotentClass_of_partialIsometry (Linking μ L ν β π) vv _ _ hv0 hv1 hv2 _ _

end Bost.Criterion.Haar.Green
