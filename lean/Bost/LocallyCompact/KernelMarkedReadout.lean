module

public import Bost.LocallyCompact.MarkedKernelSeparation
public import Bost.LocallyCompact.VectorKernelScalarDensity

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.VectorMeasure ContinuousLinearMap
open scoped VectorMeasure BoundedContinuousFunction

namespace Bost.LocallyCompact

open VectorKernelSampling

variable {X J D V : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J] [DecidableEq J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem integrable_of_bound {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasure μ] {f : Y → ℝ} (hf : StronglyMeasurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    Integrable f μ := (integrable_const M).mono' hf.aestronglyMeasurable (ae_of_all _ hM)

omit [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X] [StandardBorelSpace X] [Countable J] [MeasurableSingletonClass J] [DecidableEq J] in
private theorem integral_exteriorMarginal_map {ι : Type*} [Countable ι]
    (coord : X → CylinderCoordinates ι) (hc : Measurable coord)
    (μ : VectorMeasure (X × J) D) [IsFiniteMeasure μ.variation] (φ : X × J → ℝ)
    (hφ : StronglyMeasurable φ) {C : ℝ} (hC : ∀ z, ‖φ z‖ ≤ C)
    (f : CylinderCoordinates ι →ᵇ ℝ) :
    (∫ᵛ y, f y ∂•((exteriorMarginal μ φ).map coord)) =
      ∫ᵛ z, f (coord z.1)*φ z ∂•μ := by
  let B : ℝ →L[ℝ] D →L[ℝ] D := lsmul ℝ ℝ
  let ν := μ.withDensity φ B
  have hφi : Integrable φ μ.variation := integrable_of_bound hφ hC
  have : IsFiniteMeasure ν.variation := isFiniteMeasure_variation_scalarDensity μ hφi hC
  let g : X → ℝ := fun x => f (coord x)
  have hg : StronglyMeasurable g := f.continuous.stronglyMeasurable.comp_measurable hc
  have hgf : StronglyMeasurable (g ∘ Prod.fst : X × J → ℝ) := hg.comp_measurable measurable_fst
  change (∫ᵛ y, f y ∂[B; (ν.map Prod.fst).map coord]) = _
  rw [VectorMeasure.integral_map hc f.continuous.aestronglyMeasurable
    (integrable_of_bound hg (fun x => f.norm_coe_le_norm (coord x))),
    VectorMeasure.integral_map measurable_fst hg.aestronglyMeasurable
      (integrable_of_bound hgf (fun z => f.norm_coe_le_norm (coord z.1)))]
  exact integral_scalarDensity μ hφ hC hgf (norm_nonneg _) (fun z => f.norm_coe_le_norm (coord z.1))

theorem markedRows_eq_of_vectorTests {ι : Type*} [Countable ι]
    (coord : X → CylinderCoordinates ι) (hc : Measurable coord) (hi : Function.Injective coord)
    (B : V →L[ℝ] D →L[ℝ] V) (hfaith : ∀ {a b : D}, (∀ v, B v a = B v b) → a = b)
    (μ ν : VectorMeasure (X × J) D) [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (h : ∀ (x : X) (j : J), ∃ (U : Set X) (φ : X × J → ℝ) (C : ℝ), IsOpen U ∧ x ∈ U ∧
      StronglyMeasurable φ ∧ (∀ z, ‖φ z‖ ≤ C) ∧
      (∀ y ∈ U, ∀ k, φ (y,k) = if k = j then 1 else 0) ∧
      ∀ f ∈ cylinderPolynomials ι, ∀ v : V,
        (∫ᵛ z, (f (coord z.1)*φ z) • v ∂[B; μ]) = ∫ᵛ z, (f (coord z.1)*φ z) • v ∂[B; ν]) :
    μ = ν := by
  apply vectorMeasure_ext_of_markedCylinderTests coord hc hi μ ν
  intro x j
  obtain ⟨U,φ,C,hU,hx,hφ,hC,hmark,ht⟩ := h x j
  have hμ : Integrable φ μ.variation := integrable_of_bound hφ hC
  have hν : Integrable φ ν.variation := integrable_of_bound hφ hC
  refine ⟨U,φ,hU,hx,hμ,hν,hmark,?_⟩
  intro L f hf
  let P := (exteriorMarginal μ φ).map coord
  let Q := (exteriorMarginal ν φ).map coord
  have : IsFiniteMeasure (μ.withDensity φ (lsmul ℝ ℝ)).variation :=
    isFiniteMeasure_variation_scalarDensity μ hμ hC
  have : IsFiniteMeasure (ν.withDensity φ (lsmul ℝ ℝ)).variation :=
    isFiniteMeasure_variation_scalarDensity ν hν hC
  have : IsFiniteMeasure P.variation := inferInstanceAs
    (IsFiniteMeasure (((μ.withDensity φ (lsmul ℝ ℝ)).map Prod.fst).map coord).variation)
  have : IsFiniteMeasure Q.variation := inferInstanceAs
    (IsFiniteMeasure (((ν.withDensity φ (lsmul ℝ ℝ)).map Prod.fst).map coord).variation)
  have : IsFiniteMeasure (P-Q).variation := isFiniteMeasure_variation_sub P Q
  have : IsFiniteMeasure ((P-Q).mapRange (L : D →+ ℝ) L.continuous).variation :=
    isFiniteMeasure_variation_mapRange L (P-Q)
  have he : (∫ᵛ y, f y ∂•P) = ∫ᵛ y, f y ∂•Q := by
    rw [integral_exteriorMarginal_map coord hc μ φ hφ hC,integral_exteriorMarginal_map coord hc ν φ hφ hC]
    let g := fun z : X × J => f (coord z.1)*φ z
    have hg : StronglyMeasurable g :=
      (f.continuous.stronglyMeasurable.comp_measurable (hc.comp measurable_fst)).mul hφ
    have hb (z : X × J) : ‖g z‖ ≤ ‖f‖*C := by
      rw [show ‖g z‖ = ‖f (coord z.1)‖*‖φ z‖ from norm_mul _ _]
      exact mul_le_mul (f.norm_coe_le_norm _) (hC z) (norm_nonneg _) (norm_nonneg _)
    have hgμ := integrable_of_bound (μ := μ.variation) hg hb
    have hgν := integrable_of_bound (μ := ν.variation) hg hb
    apply hfaith
    intro v
    rw [← integral_smul_column B μ g hgμ v,← integral_smul_column B ν g hgν v]
    exact ht f hf v
  change (∫ᵛ y, f y ∂[((lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip);
    (P-Q).mapRange (L : D →+ ℝ) L.continuous]) = 0
  have hmul : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
    ext
    simp
  rw [hmul,integral_mapRange_scalar L (P-Q) (f := fun y => f y) f.continuous.stronglyMeasurable
      (norm_nonneg f) (fun y => f.norm_coe_le_norm y),
    VectorMeasure.integral_sub_vectorMeasure (f.integrable _) (f.integrable _),he,sub_self,_root_.map_zero]

end Bost.LocallyCompact
