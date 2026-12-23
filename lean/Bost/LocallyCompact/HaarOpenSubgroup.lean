module

public import Bost.LocallyCompact.HaarTransportSupport
public import Bost.CrossedProduct.Subgroup
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)

def openSubgroupMeasure (H : OpenSubgroup G) : Measure H := μ.comap (Subtype.val : H → G)

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem subgroupMeasurableEmbedding (H : OpenSubgroup G) :
    MeasurableEmbedding (Subtype.val : H → G) := MeasurableEmbedding.subtype_coe H.isOpen.measurableSet

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem map_openSubgroupMeasure (H : OpenSubgroup G) :
    (openSubgroupMeasure μ H).map (Subtype.val : H → G) = μ.restrict (H : Set G) := by
  rw [openSubgroupMeasure, (subgroupMeasurableEmbedding H).map_comap, Subtype.range_coe]

instance (H : OpenSubgroup G) [SigmaFinite μ] : SigmaFinite (openSubgroupMeasure μ H) := by
  let : SigmaFinite ((openSubgroupMeasure μ H).map (Subtype.val : H → G)) := by
    rw [map_openSubgroupMeasure]
    infer_instance
  exact SigmaFinite.of_map _ (subgroupMeasurableEmbedding H).measurable.aemeasurable inferInstance

instance [IsMulLeftInvariant μ] (H : OpenSubgroup G) : IsMulLeftInvariant (openSubgroupMeasure μ H) where
  map_mul_left_eq_self g := by
    apply (subgroupMeasurableEmbedding H).map_injective
    have hm : (fun x : G => (g : G) * x) ⁻¹' (H : Set G) = (H : Set G) := by
      ext x
      change (g : G) * x ∈ (H : Set G) ↔ x ∈ (H : Set G)
      exact ⟨fun h => (H.mul_mem_cancel_left g.property).mp h, H.mul_mem g.property⟩
    have hg : Measurable (fun x : H => g * x) :=
      ((measurable_const_mul (g : G)).comp (subgroupMeasurableEmbedding H).measurable).subtype_mk
    rw [Measure.map_map (subgroupMeasurableEmbedding H).measurable hg,
      show (Subtype.val : H → G) ∘ (fun x : H => g * x) =
        (fun x : G => (g : G) * x) ∘ (Subtype.val : H → G) from rfl,
      ← Measure.map_map (measurable_const_mul (g : G)) (subgroupMeasurableEmbedding H).measurable,
      map_openSubgroupMeasure]
    have h := (measurePreserving_mul_left μ (g : G)).restrict_preimage H.isOpen.measurableSet
    rw [hm] at h
    exact h.map_eq

instance (H : OpenSubgroup G) [IsHaarMeasure μ] : IsHaarMeasure (openSubgroupMeasure μ H) where
  toIsFiniteMeasureOnCompacts :=
    IsFiniteMeasureOnCompacts.comap' μ continuous_subtype_val (subgroupMeasurableEmbedding H)
  toIsMulLeftInvariant := inferInstance
  toIsOpenPosMeasure := IsOpenPosMeasure.comap μ H.isOpen.isOpenEmbedding_subtypeVal

variable {𝕜 A : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [CompleteSpace A] (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] [SigmaFinite μ]

instance (H : OpenSubgroup G) : (α.restrict H.toSubgroup.subtype).StronglyContinuous where
  continuous_orbit a := (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a).comp continuous_subtype_val

def extendSubgroupFun (H : OpenSubgroup G) (f : H → A) (g : G) : A :=
  by classical exact if h : g ∈ (H : Set G) then f ⟨g,h⟩ else 0

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
@[simp] theorem extendSubgroupFun_coe (H : OpenSubgroup G) (f : H → A) (g : H) :
    extendSubgroupFun H f g = f g := by simp [extendSubgroupFun]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
@[simp] theorem extendSubgroupFun_off (H : OpenSubgroup G) (f : H → A) {g : G} (hg : g ∉ (H : Set G)) :
    extendSubgroupFun H f g = 0 := by simp [extendSubgroupFun, hg]

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
omit [SigmaFinite μ] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem integrable_extendSubgroupFun (H : OpenSubgroup G) {f : H → A}
    (hf : Integrable f (openSubgroupMeasure μ H)) : Integrable (extendSubgroupFun H f) μ := by
  have hi : Integrable (extendSubgroupFun H f) (μ.restrict (H : Set G)) := by
    rw [← map_openSubgroupMeasure]
    exact (subgroupMeasurableEmbedding H).integrable_map_iff.mpr (by simpa [Function.comp_def] using hf)
  have he : (H : Set G).indicator (extendSubgroupFun H f) = extendSubgroupFun H f := by
    funext g
    by_cases hg : g ∈ (H : Set G) <;> simp [hg]
  rw [← he]
  exact (integrable_indicator_iff H.isOpen.measurableSet).2 hi

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
omit [SigmaFinite μ] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem integral_norm_extendSubgroupFun (H : OpenSubgroup G) (f : H → A) :
    (∫ g, ‖extendSubgroupFun H f g‖ ∂μ) = ∫ h, ‖f h‖ ∂openSubgroupMeasure μ H := by
  have he : (H : Set G).indicator (fun g => ‖extendSubgroupFun H f g‖) = fun g => ‖extendSubgroupFun H f g‖ := by
    funext g
    by_cases hg : g ∈ (H : Set G) <;> simp [hg]
  rw [← he, integral_indicator H.isOpen.measurableSet, ← map_openSubgroupMeasure,
    (subgroupMeasurableEmbedding H).integral_map]
  simp only [extendSubgroupFun_coe]

end Bost.LocallyCompact
