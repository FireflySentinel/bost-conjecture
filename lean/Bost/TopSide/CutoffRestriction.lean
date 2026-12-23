module

public import Bost.TopSide.Cutoff
public import Bost.LocallyCompact.HaarFunctoriality

@[expose] public section

noncomputable section
open scoped ZeroAtInfty
open Filter Set MeasureTheory MeasureTheory.Measure Topology
open Bost.Analytic Bost.LocallyCompact

namespace Bost.TopSide.Cutoff

variable {G Y Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ProperSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ProperSMul G Z]
  {μ : Measure G} [IsHaarMeasure μ]
  {e : Z → Y} (he : IsClosedEmbedding e) (hG : ∀ (g : G) (z : Z), e (g • z) = g • e z)

variable (c : Cutoff μ Y) (𝕜 : Type*) [RCLike 𝕜]

def restrict : Cutoff μ Z := by
  let f : C(Z, ℝ) := c.function.comp ⟨e,he.continuous⟩
  refine ⟨f, ?_, fun z => c.nonneg (e z), fun z => ?_⟩
  · have hc : IsCompact (e ⁻¹' tsupport c.function) := he.isCompact_preimage c.compactSupport
    refine hc.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_closure.preimage he.continuous))
    intro z hz
    exact subset_closure hz
  · change (∫ g : G, c.function (e (g⁻¹ • z)) ∂μ) = 1
    simpa only [hG] using c.normalize (e z)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] [T2Space Y] [ProperSMul G Y] [T2Space Z] [ProperSMul G Z] [μ.IsHaarMeasure] in
@[simp] theorem restrict_apply (z : Z) : (c.restrict he hG).function z = c.function (e z) := rfl

omit [SecondCountableTopology G] [T2Space G] [BorelSpace G] [T2Space Y] [T2Space Z] [μ.IsHaarMeasure] in
theorem coefficient_restrict (s : ℝ) (g : G) :
    (c.restrict he hG).coefficient 𝕜 s g = restrictClosedC0Hom he (c.coefficient 𝕜 s g) := by
  ext z
  simp only [coefficient_apply, restrictClosedC0Hom_apply, cutoffCoefficient, restrict_apply]
  rw [hG]

include hG in
omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space Y] [T2Space Z] in
theorem restrictClosedC0Hom_equivariant (g : G) (f : C₀(Y, 𝕜)) :
    restrictClosedC0Hom he (zeroAtInftyAction (𝕜 := 𝕜) g f) =
      zeroAtInftyAction (𝕜 := 𝕜) g (restrictClosedC0Hom he f) := by
  ext z
  simp only [restrictClosedC0Hom_apply, zeroAtInftyAction_apply, hG]

omit [T2Space Y] [T2Space Z] in
theorem continuous_restrictClosedC0Hom : Continuous (restrictClosedC0Hom (𝕜 := 𝕜) he) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f k
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg (f - k))).mpr
  intro z
  change ‖(f-k) (e z)‖ ≤ ‖f-k‖
  exact (f-k).toBCF.norm_coe_le_norm (e z)

def restrictHom :
    HaarCrossedProduct (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y) (A := 𝕜)) μ →ₙₐ[𝕜]
    HaarCrossedProduct (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Z) (A := 𝕜)) μ :=
  HaarCrossedProduct.mapCoefficients (restrictClosedC0Hom he) (continuous_restrictClosedC0Hom he 𝕜)
    (restrictClosedC0Hom_equivariant he hG 𝕜)

omit [T2Space G] [T2Space Y] [T2Space Z] in
theorem continuous_restrictHom : Continuous (restrictHom (μ := μ) he hG 𝕜) :=
  HaarCrossedProduct.continuous_mapCoefficients _ _ _

omit [T2Space Y] [T2Space Z] in
theorem restrictHom_projection (s : ℝ) :
    restrictHom (μ := μ) he hG 𝕜 (c.projection 𝕜 s) = (c.restrict he hG).projection 𝕜 s := by
  apply HaarCrossedProduct.ext
  have hl := HaarCrossedProduct.coe_mapCoefficients (restrictClosedC0Hom he)
    (continuous_restrictClosedC0Hom he 𝕜) (restrictClosedC0Hom_equivariant he hG 𝕜)
    (c.projection 𝕜 s)
  have ha : (c.projection 𝕜 s : G → C₀(Y, 𝕜)) =ᵐ[μ] c.coefficient 𝕜 s :=
    HaarCrossedProduct.coe_ofIntegrable _ _
  have hb : ((c.restrict he hG).projection 𝕜 s : G → C₀(Z, 𝕜)) =ᵐ[μ]
      (c.restrict he hG).coefficient 𝕜 s := HaarCrossedProduct.coe_ofIntegrable _ _
  refine hl.trans ((ha.fun_comp (restrictClosedC0Hom he)).trans ?_)
  have heq : (fun g => restrictClosedC0Hom he (c.coefficient 𝕜 s g)) =ᵐ[μ]
      (c.restrict he hG).coefficient 𝕜 s :=
    ae_of_all _ (fun g => (c.coefficient_restrict he hG 𝕜 s g).symm)
  exact heq.trans hb.symm

end Bost.TopSide.Cutoff
