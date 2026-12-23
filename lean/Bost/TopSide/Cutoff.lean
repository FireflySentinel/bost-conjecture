module

public import Bost.LocallyCompact.C0Action
public import Bost.LocallyCompact.HaarModular
public import Bost.LocallyCompact.HaarInvolution
public import Bost.LocallyCompact.HaarContinuousFamilies

@[expose] public section

noncomputable section
open scoped Pointwise ZeroAtInfty NNReal
open Filter Set MeasureTheory MeasureTheory.Measure Topology ZeroAtInftyContinuousMap
open Bost.Analytic Bost.LocallyCompact

namespace Bost.TopSide

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

def modularFunction (g : G) : ℝ := (modularCharacter g⁻¹ : ℝ)

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modularFunction_pos (g : G) : 0 < modularFunction g :=
  NNReal.coe_pos.mpr (modularCharacterFun_pos g⁻¹)

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modularFunction_mul (g h : G) :
    modularFunction (g * h) = modularFunction g * modularFunction h := by
  simp only [modularFunction, mul_inv_rev, map_mul, NNReal.coe_mul, mul_comm]

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modularFunction_one : modularFunction (1 : G) = 1 := by
  simp [modularFunction]

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modularFunction_inv (g : G) : modularFunction g⁻¹ = (modularFunction g)⁻¹ := by
  have h : modularFunction g * modularFunction g⁻¹ = 1 := by
    rw [← modularFunction_mul, mul_inv_cancel, modularFunction_one]
  exact eq_inv_of_mul_eq_one_right h

theorem continuous_modularFunction : Continuous (modularFunction (G := G)) :=
  NNReal.continuous_coe.comp ((continuous_modularCharacter (haar (G := G))).comp continuous_inv)

def modularPower (s : ℝ) (g : G) : ℝ := modularFunction g ^ s

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modularPower_mul (s : ℝ) (g h : G) :
    modularPower s (g * h) = modularPower s g * modularPower s h := by
  rw [modularPower, modularFunction_mul,
    Real.mul_rpow (modularFunction_pos g).le (modularFunction_pos h).le]
  rfl

theorem continuous_modularPower : Continuous fun p : ℝ × G => modularPower p.1 p.2 :=
  (continuous_modularFunction.comp continuous_snd).rpow continuous_fst
    (fun p => Or.inl (modularFunction_pos p.2).ne')

theorem continuous_modularPower_right (s : ℝ) : Continuous (modularPower (G := G) s) :=
  continuous_modularFunction.rpow_const (fun g => Or.inl (modularFunction_pos g).ne')

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modularCharacter_mul_modularPower (g : G) :
    (modularCharacter g : ℝ) * modularPower (-1/2) g⁻¹ = modularPower (-1/2) g := by
  have ha : 0 < modularFunction g⁻¹ := modularFunction_pos g⁻¹
  have h1 : (modularCharacter g : ℝ) = modularFunction g⁻¹ := by simp [modularFunction]
  have h2 : modularFunction g = (modularFunction g⁻¹)⁻¹ := by rw [modularFunction_inv, inv_inv]
  calc (modularCharacter g : ℝ) * modularPower (-1/2) g⁻¹
      = modularFunction g⁻¹ ^ (1 : ℝ) * modularFunction g⁻¹ ^ (-1/2 : ℝ) := by
        rw [h1, Real.rpow_one]; rfl
    _ = modularFunction g⁻¹ ^ (1 + (-1/2) : ℝ) := (Real.rpow_add ha _ _).symm
    _ = modularFunction g⁻¹ ^ (-(-1/2) : ℝ) := by norm_num
    _ = modularPower (-1/2) g := by
        rw [modularPower, h2, Real.inv_rpow ha.le, Real.rpow_neg ha.le]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ProperSMul G Y]

structure Cutoff (μ : Measure G) (Y : Type*) [TopologicalSpace Y] [MulAction G Y] where
  function : C(Y, ℝ)
  compactSupport : HasCompactSupport function
  nonneg : ∀ y, 0 ≤ function y
  normalize : ∀ y, ∫ g : G, function (g⁻¹ • y) ∂μ = 1

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space Y] in
theorem hasCompactSupport_orbit {f : C(Y, ℝ)} (hf : HasCompactSupport f) (y : Y) :
    HasCompactSupport (fun g : G => f (g⁻¹ • y)) := by
  let D := {g : G | (g • tsupport f ∩ {y}).Nonempty}
  have hD : IsCompact D := ProperSMul.isCompact_setOfPred_inter_nonempty hf isCompact_singleton
  refine hD.of_isClosed_subset isClosed_closure (closure_minimal ?_ hD.isClosed)
  intro g hg
  exact ⟨y, ⟨g⁻¹ • y, subset_closure hg, smul_inv_smul g y⟩, mem_singleton y⟩

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space Y] in
theorem integrable_orbit (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {f : C(Y, ℝ)}
    (hf : HasCompactSupport f) (y : Y) : Integrable (fun g : G => f (g⁻¹ • y)) μ :=
  (f.continuous.comp (continuous_inv.smul continuous_const)).integrable_of_hasCompactSupport
    (hasCompactSupport_orbit hf y)

namespace Cutoff

variable {μ : Measure G} (c : Cutoff μ Y) (𝕜 : Type*) [RCLike 𝕜]

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space Y] in
theorem integrable [IsFiniteMeasureOnCompacts μ] (y : Y) :
    Integrable (fun g : G => c.function (g⁻¹ • y)) μ :=
  integrable_orbit μ c.compactSupport y

def coefficient (s : ℝ) (g : G) : C₀(Y, 𝕜) := by
  let f := fun y => algebraMap ℝ 𝕜 (modularPower s g * cutoffCoefficient c.function g y)
  have hf : Continuous f := (algebraMap_isometry ℝ 𝕜).continuous.comp
    (continuous_const.mul (Real.continuous_sqrt.comp
      (c.function.continuous.mul (c.function.continuous.comp (continuous_const_smul g⁻¹)))))
  have hs : Function.support f ⊆ tsupport c.function := by
    intro x hx
    by_contra h
    have h0 := image_eq_zero_of_notMem_tsupport h
    exact hx (by simp [f, cutoffCoefficient, h0])
  have hc : HasCompactSupport f :=
    c.compactSupport.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_closure)
  exact ⟨⟨f,hf⟩, hc.is_zero_at_infty⟩

omit [SecondCountableTopology G] [T2Space G] [BorelSpace G] [T2Space Y] in
@[simp] theorem coefficient_apply (s : ℝ) (g : G) (y : Y) :
    c.coefficient 𝕜 s g y = algebraMap ℝ 𝕜 (modularPower s g * cutoffCoefficient c.function g y) :=
  rfl

omit [T2Space Y] in
theorem continuous_coefficient_uncurry :
    Continuous fun p : ℝ × G => c.coefficient 𝕜 p.1 p.2 := by
  refine continuous_of_compact_support_family (fun p : ℝ × G => c.coefficient 𝕜 p.1 p.2) ?_
    c.compactSupport ?_
  · simp only [coefficient_apply, cutoffCoefficient]
    exact (algebraMap_isometry ℝ 𝕜).continuous.comp
      ((continuous_modularPower.comp continuous_fst).mul
        (Real.continuous_sqrt.comp ((c.function.continuous.comp continuous_snd).mul
          (c.function.continuous.comp (continuous_fst.snd.inv.smul continuous_snd)))))
  · intro p y hy
    simp [cutoffCoefficient, image_eq_zero_of_notMem_tsupport hy]

omit [T2Space Y] in
theorem continuous_coefficient (s : ℝ) : Continuous (c.coefficient 𝕜 s) := by
  refine continuous_of_compact_support_family (c.coefficient 𝕜 s) ?_ c.compactSupport ?_
  · simp only [coefficient_apply, cutoffCoefficient]
    exact (algebraMap_isometry ℝ 𝕜).continuous.comp
      (((continuous_modularPower_right s).comp continuous_fst).mul
        (Real.continuous_sqrt.comp ((c.function.continuous.comp continuous_snd).mul
          (c.function.continuous.comp (continuous_fst.inv.smul continuous_snd)))))
  · intro g y hy
    simp [cutoffCoefficient, image_eq_zero_of_notMem_tsupport hy]

def supportSet : Set G := {g : G | (g • tsupport c.function ∩ tsupport c.function).Nonempty}

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] [T2Space Y] in
theorem isCompact_supportSet : IsCompact c.supportSet :=
  ProperSMul.isCompact_setOfPred_inter_nonempty c.compactSupport c.compactSupport

omit [SecondCountableTopology G] [T2Space G] [BorelSpace G] [T2Space Y] in
theorem coefficient_eq_zero (s : ℝ) {g : G} (hg : g ∉ c.supportSet) :
    c.coefficient 𝕜 s g = 0 := by
  ext y
  by_cases hy : c.function y = 0
  · simp [cutoffCoefficient, hy]
  · have hy' : c.function (g⁻¹ • y) = 0 := by
      by_contra h
      exact hg ⟨y, ⟨g⁻¹ • y, subset_closure h, smul_inv_smul g y⟩, subset_closure hy⟩
    simp [cutoffCoefficient, hy']

omit [SecondCountableTopology G] [BorelSpace G] [T2Space Y] in
theorem hasCompactSupport_coefficient (s : ℝ) : HasCompactSupport (c.coefficient 𝕜 s) := by
  refine c.isCompact_supportSet.of_isClosed_subset isClosed_closure
    (closure_minimal ?_ c.isCompact_supportSet.isClosed)
  intro g hg
  by_contra h
  exact hg (c.coefficient_eq_zero 𝕜 s h)

omit [T2Space Y] in
theorem integrable_coefficient [IsFiniteMeasureOnCompacts μ] (s : ℝ) :
    Integrable (c.coefficient 𝕜 s) μ :=
  (c.continuous_coefficient 𝕜 s).integrable_of_hasCompactSupport (c.hasCompactSupport_coefficient 𝕜 s)

variable [IsHaarMeasure μ]

def projection (s : ℝ) :
    HaarCrossedProduct (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y) (A := 𝕜)) μ :=
  HaarCrossedProduct.ofIntegrable (c.coefficient 𝕜 s) (c.integrable_coefficient 𝕜 s)

omit [T2Space Y] in
theorem continuous_projection : Continuous fun s : ℝ => c.projection 𝕜 s :=
  continuous_ofIntegrable_family (c.continuous_coefficient_uncurry 𝕜)
    (fun s => c.integrable_coefficient 𝕜 s) c.isCompact_supportSet
    (fun s _ hg => c.coefficient_eq_zero 𝕜 s hg)

private def evaluate (y : Y) : C₀(Y, 𝕜) →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun f => f y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by
      change ‖f y‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact f.toBCF.norm_coe_le_norm y)

omit [T2Space Y] in
theorem convolution_coefficient (s : ℝ) (g : G) :
    twistedConvolution (zeroAtInftyAction (𝕜 := 𝕜)) μ (c.coefficient 𝕜 s) (c.coefficient 𝕜 s) g =
      c.coefficient 𝕜 s g := by
  let α := zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y) (A := 𝕜)
  let f (h : G) := convolutionKernel α (c.coefficient 𝕜 s) (c.coefficient 𝕜 s) (h,g)
  have hF : Integrable f μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · change Continuous fun h => c.coefficient 𝕜 s h * α h (c.coefficient 𝕜 s (h⁻¹ * g))
      exact (c.continuous_coefficient 𝕜 s).mul
        (α.continuous_uncurry.comp (continuous_id.prodMk
          ((c.continuous_coefficient 𝕜 s).comp (continuous_inv.mul continuous_const))))
    · have hs : Function.support f ⊆ tsupport (c.coefficient 𝕜 s) := by
        intro h hh
        by_contra hc
        apply hh
        change c.coefficient 𝕜 s h * α h (c.coefficient 𝕜 s (h⁻¹ * g)) = 0
        rw [image_eq_zero_of_notMem_tsupport hc, zero_mul]
      exact (c.hasCompactSupport_coefficient 𝕜 s).of_isClosed_subset isClosed_closure
        (closure_minimal hs isClosed_closure)
  ext y
  change evaluate (𝕜 := 𝕜) y (∫ h, f h ∂μ) = c.coefficient 𝕜 s g y
  rw [← (evaluate (𝕜 := 𝕜) y).integral_comp_comm hF]
  calc
    (∫ h, evaluate (𝕜 := 𝕜) y (f h) ∂μ) =
        ∫ h, c.coefficient 𝕜 s g y * algebraMap ℝ 𝕜 (c.function (h⁻¹ • y)) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro h
      change c.coefficient 𝕜 s h y * c.coefficient 𝕜 s (h⁻¹ * g) (h⁻¹ • y) = _
      simp only [coefficient_apply, ← map_mul]
      congr 1
      calc
        (modularPower s h * cutoffCoefficient c.function h y) *
            (modularPower s (h⁻¹ * g) * cutoffCoefficient c.function (h⁻¹ * g) (h⁻¹ • y)) =
          (modularPower s h * modularPower s (h⁻¹ * g)) *
            (cutoffCoefficient c.function h y *
              cutoffCoefficient c.function (h⁻¹ * g) (h⁻¹ • y)) := by ring
        _ = _ := by
          rw [← modularPower_mul, mul_inv_cancel_left, cutoffCoefficient_mul _ c.nonneg]
          ring
    _ = c.coefficient 𝕜 s g y := by
      let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealLI.toContinuousLinearMap
      change (∫ h, c.coefficient 𝕜 s g y * L (c.function (h⁻¹ • y)) ∂μ) = _
      have hi := L.integrable_comp (c.integrable y)
      rw [integral_const_mul_of_integrable hi, L.integral_comp_comm (c.integrable y), c.normalize]
      change c.coefficient 𝕜 s g y * (algebraMap ℝ 𝕜) 1 = _
      simp

omit [T2Space Y] in
theorem projection_idempotent (s : ℝ) : c.projection 𝕜 s * c.projection 𝕜 s = c.projection 𝕜 s := by
  apply HaarCrossedProduct.ext
  let α := zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y) (A := 𝕜)
  have he : (c.projection 𝕜 s : G → C₀(Y, 𝕜)) =ᵐ[μ] c.coefficient 𝕜 s :=
    HaarCrossedProduct.coe_ofIntegrable (α := α) (c.coefficient 𝕜 s) (c.integrable_coefficient 𝕜 s)
  have hidem : twistedConvolution α μ (c.coefficient 𝕜 s) (c.coefficient 𝕜 s) =ᵐ[μ]
      c.coefficient 𝕜 s := ae_of_all _ (c.convolution_coefficient 𝕜 s)
  exact (HaarCrossedProduct.coe_mul _ _).trans
    ((twistedConvolution_congr _ _ he he).trans (hidem.trans he.symm))

omit [SecondCountableTopology G] [T2Space G] [BorelSpace G] in
omit [T2Space Y] [μ.IsHaarMeasure] in
theorem starRepresentative_coefficient (g : G) :
    starRepresentative (zeroAtInftyAction (𝕜 := 𝕜)) (c.coefficient 𝕜 (-1/2)) g =
      c.coefficient 𝕜 (-1/2) g := by
  ext y
  change (modularCharacter g : ℝ) • star (c.coefficient 𝕜 (-1/2) g⁻¹ (g⁻¹ • y)) =
    c.coefficient 𝕜 (-1/2) g y
  simp only [coefficient_apply, cutoffCoefficient_adjoint]
  have hs (r : ℝ) : star ((algebraMap ℝ 𝕜) r) = (algebraMap ℝ 𝕜) r := RCLike.conj_ofReal r
  rw [hs, Algebra.smul_def, ← map_mul, ← mul_assoc, modularCharacter_mul_modularPower]

omit [T2Space Y] in
theorem projection_selfAdjoint [InnerRegular μ] :
    star (c.projection 𝕜 (-1/2)) = c.projection 𝕜 (-1/2) := by
  apply HaarCrossedProduct.ext
  let α := zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y) (A := 𝕜)
  have he : (c.projection 𝕜 (-1/2) : G → C₀(Y, 𝕜)) =ᵐ[μ] c.coefficient 𝕜 (-1/2) :=
    HaarCrossedProduct.coe_ofIntegrable (α := α) _ _
  have hs : starRepresentative α (c.coefficient 𝕜 (-1/2)) =ᵐ[μ] c.coefficient 𝕜 (-1/2) :=
    Filter.Eventually.of_forall (c.starRepresentative_coefficient 𝕜)
  exact (HaarCrossedProduct.coe_star α μ _).trans
    ((starRepresentative_congr α μ he).trans (hs.trans he.symm))

end Cutoff
end Bost.TopSide
