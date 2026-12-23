module

public import Bost.LocallyCompact.HaarCutoffK
public import Bost.LocallyCompact.HaarFunctoriality

@[expose] public section

noncomputable section
open scoped ZeroAtInfty
open Filter Set MeasureTheory MeasureTheory.Measure Topology
open Bost.Analytic

namespace Bost.LocallyCompact.HaarCutoff

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ProperSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ProperSMul G Y]
  {μ : Measure G} [IsHaarMeasure μ] [SFinite μ]
  {e : Y → X} (he : IsClosedEmbedding e) (hG : ∀ (g : G) (y : Y), e (g • y) = g • e y)

variable (c : HaarCutoff (X := X) μ) (𝕜 : Type) [RCLike 𝕜]

def restrict : HaarCutoff (X := Y) μ := by
  let f : C(Y, ℝ) := c.function.comp ⟨e,he.continuous⟩
  refine ⟨f, ?_, fun y => c.nonneg (e y), fun y => ?_, fun y => ?_⟩
  · have hc : IsCompact (e ⁻¹' tsupport c.function) := he.isCompact_preimage c.compactSupport
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ (isClosed_closure.preimage he.continuous))
    intro y hy
    exact subset_closure hy
  · change Integrable (fun g : G => c.function (e (g⁻¹ • y))) μ
    simpa only [hG] using c.integrable_orbit (e y)
  · change (∫ g : G, c.function (e (g⁻¹ • y)) ∂μ) = 1
    simpa only [hG] using c.normalize (e y)

omit [SecondCountableTopology G] [T2Space G] [BorelSpace G] [T2Space X] [T2Space Y] [μ.IsHaarMeasure] [SFinite μ] in
theorem coefficient_restrict (g : G) :
    (c.restrict he hG).coefficient 𝕜 g = restrictClosedC0Hom he (c.coefficient 𝕜 g) := by
  ext y
  simp only [coefficient_apply, restrictClosedC0Hom_apply, cutoffCoefficient]
  change (algebraMap ℝ 𝕜) (halfModular g * Real.sqrt (c.function (e y) *
    c.function (e (g⁻¹ • y)))) = _
  rw [hG]

include hG in
omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space X] [T2Space Y] in
theorem restrictClosedC0Hom_equivariant (g : G) (f : C₀(X, 𝕜)) :
    restrictClosedC0Hom he (zeroAtInftyAction (𝕜 := 𝕜) g f) =
      zeroAtInftyAction (𝕜 := 𝕜) g (restrictClosedC0Hom he f) := by
  ext y
  simp only [restrictClosedC0Hom_apply, zeroAtInftyAction_apply, hG]

omit [T2Space X] [T2Space Y] in
theorem continuous_restrictClosedC0Hom :
    Continuous (restrictClosedC0Hom (𝕜 := 𝕜) he) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f k
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg (f - k))).mpr
  intro y
  change ‖(f-k) (e y)‖ ≤ ‖f-k‖
  exact (f-k).toBCF.norm_coe_le_norm (e y)

def restrictHaar :
    HaarCrossedProduct (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := X) (A := 𝕜)) μ →ₙₐ[𝕜]
    HaarCrossedProduct (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y) (A := 𝕜)) μ :=
  HaarCrossedProduct.mapCoefficients (restrictClosedC0Hom he) (continuous_restrictClosedC0Hom he 𝕜)
    (restrictClosedC0Hom_equivariant he hG 𝕜)

theorem continuous_restrictHaar :
    Continuous (restrictHaar (μ := μ) he hG 𝕜) :=
  HaarCrossedProduct.continuous_mapCoefficients _ _ _

theorem restrictHaar_projection :
    restrictHaar (μ := μ) he hG 𝕜 (c.projection 𝕜) = (c.restrict he hG).projection 𝕜 := by
  apply HaarCrossedProduct.ext
  have hl := HaarCrossedProduct.coe_mapCoefficients (restrictClosedC0Hom he)
    (continuous_restrictClosedC0Hom he 𝕜) (restrictClosedC0Hom_equivariant he hG 𝕜) (c.projection 𝕜)
  have ha : (c.projection 𝕜 : G → C₀(X, 𝕜)) =ᵐ[μ] c.coefficient 𝕜 :=
    HaarCrossedProduct.coe_ofIntegrable _ _
  have hb : ((c.restrict he hG).projection 𝕜 : G → C₀(Y, 𝕜)) =ᵐ[μ]
      (c.restrict he hG).coefficient 𝕜 := HaarCrossedProduct.coe_ofIntegrable _ _
  refine hl.trans ((ha.fun_comp (restrictClosedC0Hom he)).trans ?_)
  have heq : (fun g => restrictClosedC0Hom he (c.coefficient 𝕜 g)) =ᵐ[μ]
      (c.restrict he hG).coefficient 𝕜 :=
    ae_of_all _ (fun g => (c.coefficient_restrict he hG 𝕜 g).symm)
  exact heq.trans hb.symm

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

theorem restrictHaar_cutoffKZero :
    nonUnitalKComparisonMap (𝕜 := 𝕜)
      (E := CutoffAlgebra 𝕜 X μ) (R := CutoffAlgebra 𝕜 Y μ)
      (restrictHaar (μ := μ) he hG 𝕜)
      (continuous_restrictHaar he hG 𝕜) 0 (c.cutoffKZero 𝕜) = (c.restrict he hG).cutoffKZero 𝕜 := by
  have h := map_idealIdempotentKZero_eq (𝕜 := 𝕜)
    (A := CutoffAlgebra 𝕜 X μ) (D := CutoffAlgebra 𝕜 Y μ) (restrictHaar (μ := μ) he hG 𝕜)
    (continuous_restrictHaar he hG 𝕜) (c.projection 𝕜) (c.projection_idempotent 𝕜)
    ((c.restrict he hG).projection 𝕜) ((c.restrict he hG).projection_idempotent 𝕜)
    (c.restrictHaar_projection he hG 𝕜)
  simpa only [cutoffKZero] using h

end Bost.LocallyCompact.HaarCutoff
