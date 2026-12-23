module

public import Bost.LocallyCompact.KernelMeasureSeparation
public import Mathlib.Topology.Bases
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.VectorMeasure
open scoped VectorMeasure

namespace Bost.LocallyCompact

variable {X J D : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [NormedAddCommGroup D]

theorem vectorMeasure_ext_of_local_mark_restrictions (μ ν : VectorMeasure (X × J) D)
    (h : ∀ (x : X) (j : J), ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      μ.restrict (U ×ˢ {j}) = ν.restrict (U ×ˢ {j})) :
    μ = ν := by
  let m := (μ-ν).variation
  have hj (j : J) : m (univ ×ˢ {j}) = 0 := by
    choose U hU hx hμ using fun x => h x j
    obtain ⟨V,hV,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
    let : Countable V := hV.to_subtype
    have hU' : (⋃ x : V, U x.val) = univ := by
      rw [iUnion_subtype,hcover]
      exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x,hx x⟩
    have hP : (⋃ x : V, U x.val ×ˢ ({j} : Set J)) = univ ×ˢ {j} := by
      rw [← iUnion_prod_const,hU']
    have hz (x : V) : m (U x.val ×ˢ {j}) = 0 := by
      have hMeas : MeasurableSet (U x.val ×ˢ ({j} : Set J)) :=
        (hU x.val).measurableSet.prod (measurableSet_singleton j)
      have he : (μ-ν).restrict (U x.val ×ˢ {j}) = 0 := by
        rw [VectorMeasure.restrict_sub,hμ x.val,sub_self]
      have hvar := congrArg (fun v : VectorMeasure (X × J) D => v.variation univ) he
      simpa only [variation_restrict hMeas,Measure.restrict_apply_univ,variation_zero,Measure.coe_zero,Pi.zero_apply] using hvar
    rw [← hP]
    exact measure_iUnion_null hz
  have hP : (⋃ j : J, (univ : Set X) ×ˢ ({j} : Set J)) = univ := by
    ext ⟨x,j⟩
    simp only [mem_univ,iff_true]
    exact mem_iUnion.mpr ⟨j,mem_univ _,mem_singleton _⟩
  have hzero : m univ = 0 := hP ▸ measure_iUnion_null hj
  exact sub_eq_zero.mp (variation_eq_zero.mp (Measure.measure_univ_eq_zero.mp hzero))

variable [NormedSpace ℝ D] [CompleteSpace D] [DecidableEq J]

def exteriorMarginal (μ : VectorMeasure (X × J) D) (φ : X × J → ℝ) : VectorMeasure X D :=
  (μ.withDensity φ (ContinuousLinearMap.lsmul ℝ ℝ)).map Prod.fst

omit [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X] [Countable J] in
private theorem exteriorMarginal_at_isolated_mark (μ : VectorMeasure (X × J) D)
    [IsFiniteMeasure μ.variation] {φ : X × J → ℝ} (hφ : μ.Integrable φ) {E : Set X}
    (hE : MeasurableSet E) (j : J) (he : ∀ x ∈ E, ∀ k, φ (x,k) = if k = j then 1 else 0) :
    exteriorMarginal μ φ E = μ (E ×ˢ ({j} : Set J)) := by
  classical
  let S : Set (X × J) := Prod.fst ⁻¹' E
  let T : Set (X × J) := (univ : Set X) ×ˢ ({j} : Set J)
  let B : ℝ →L[ℝ] D →L[ℝ] D := ContinuousLinearMap.lsmul ℝ ℝ
  have hS : MeasurableSet S := measurable_fst hE
  have hT : MeasurableSet T := MeasurableSet.univ.prod (measurableSet_singleton j)
  have hST : S ∩ T = E ×ˢ ({j} : Set J) := by ext ⟨x,k⟩; simp [S,T]
  have hp : ∀ᵐ p ∂μ.variation, p ∈ S → φ p = T.indicator (fun _ => (1:ℝ)) p :=
    Filter.Eventually.of_forall fun p hp => by
      simpa only [T,indicator_apply,mem_prod,mem_univ,mem_singleton_iff,true_and] using he p.1 hp p.2
  rw [exteriorMarginal,VectorMeasure.map_apply _ measurable_fst hE,VectorMeasure.withDensity_apply hφ]
  change ∫ᵛ p in S, φ p ∂[B; μ] = _
  rw [VectorMeasure.setIntegral_congr_ae hp,VectorMeasure.setIntegral_indicator hS hT,hST,
    VectorMeasure.setIntegral_const]
  change (1:ℝ) • μ (E ×ˢ ({j} : Set J)) = _
  exact one_smul _ _

theorem vectorMeasure_ext_of_markedCylinderTests {ι : Type*} [Countable ι] [StandardBorelSpace X]
    (coord : X → CylinderCoordinates ι) (hc : Measurable coord) (hi : Function.Injective coord)
    (μ ν : VectorMeasure (X × J) D) [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (h : ∀ (x : X) (j : J), ∃ (U : Set X) (φ : X × J → ℝ), IsOpen U ∧ x ∈ U ∧
      μ.Integrable φ ∧ ν.Integrable φ ∧ (∀ y ∈ U, ∀ k, φ (y,k) = if k = j then 1 else 0) ∧
      ∀ L : D →L[ℝ] ℝ, ∀ f ∈ cylinderPolynomials ι,
        ∫ᵛ y, f y ∂<•(((exteriorMarginal μ φ).map coord-(exteriorMarginal ν φ).map coord).mapRange
          (L : D →+ ℝ) L.continuous) = 0) : μ = ν := by
  apply vectorMeasure_ext_of_local_mark_restrictions
  intro x j
  obtain ⟨U,φ,hU,hx,hμφ,hνφ,hφ,ht⟩ := h x j
  have hm := vectorMeasure_ext_of_cylinder_polynomials coord hc hi (exteriorMarginal μ φ) (exteriorMarginal ν φ) ht
  refine ⟨U,hU,hx,?_⟩
  ext V hV
  let E := (fun y : X => (y,j)) ⁻¹' V ∩ U
  have hE : MeasurableSet E := (measurable_id.prodMk measurable_const hV).inter hU.measurableSet
  have hprod : V ∩ (U ×ˢ ({j} : Set J)) = E ×ˢ ({j} : Set J) := by
    ext ⟨y,k⟩
    simp only [E,mem_inter_iff,mem_prod,mem_singleton_iff,mem_preimage]
    constructor
    · rintro ⟨hy,hu,rfl⟩; exact ⟨⟨hy,hu⟩,rfl⟩
    · rintro ⟨⟨hy,hu⟩,rfl⟩; exact ⟨hy,hu,rfl⟩
  rw [VectorMeasure.restrict_apply _ (hU.measurableSet.prod (measurableSet_singleton j)) hV,
    VectorMeasure.restrict_apply _ (hU.measurableSet.prod (measurableSet_singleton j)) hV,hprod]
  exact (exteriorMarginal_at_isolated_mark μ hμφ hE j (fun y hy => hφ y hy.2)).symm.trans
    ((congrArg (fun K : VectorMeasure X D => K E) hm).trans
      (exteriorMarginal_at_isolated_mark ν hνφ hE j (fun y hy => hφ y hy.2)))

end Bost.LocallyCompact
