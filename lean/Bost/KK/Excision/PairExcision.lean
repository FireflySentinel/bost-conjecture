module

public import Bost.KK.Excision.Main
public import Bost.KK.Excision.FunctionLift
public import Bost.KK.Excision.ProperWeights
public import Bost.KK.Excision.SectionLift
public import Bost.Criterion.Simplicial.Extension

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure Set Topology
open scoped ZeroAtInfty ComplexOrder

namespace Bost.KK.Excision

open Bost.Analytic Bost.Simplicial

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {Y Y₀ Y₁ : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G Y]
  [TopologicalSpace Y₀] [T2Space Y₀] [LocallyCompactSpace Y₀] [SecondCountableTopology Y₀]
  [MulAction G Y₀] [ContinuousSMul G Y₀] [TopologicalSpace Y₁] [T2Space Y₁]
  [LocallyCompactSpace Y₁] [SecondCountableTopology Y₁] [MulAction G Y₁] [ContinuousSMul G Y₁]
  (j : C(Y₀, Y)) (hj : ∀ (g : G) (y : Y₀), j (g • y) = g • j y) (ho : IsOpenEmbedding j)
  (i : C(Y₁, Y)) (hi : ∀ (g : G) (y : Y₁), i (g • y) = g • i y) (hc : IsClosedEmbedding i)
  (hr : range i = (range j)ᶜ)

omit [T2Space G] [SecondCountableTopology G] [MulAction G Y₁] [ContinuousSMul G Y₁] in
theorem exists_averageData [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    (hc : IsClosedEmbedding i) : Nonempty (AverageData (G := G) μ i) := by
  obtain ⟨σ, hn, hs, hp⟩ := exists_positive_section hc
  obtain ⟨c, c', h1, h2, h3, h4, h5⟩ := exists_sectionWeights (Y := Y) μ
  exact ⟨⟨σ, hn, hs, hp, c, c', h1, fun y => (h2 y).1, fun y => (h2 y).2, h3, h4, h5⟩⟩

omit [T2Space G] [SecondCountableTopology G] in
include hr in
theorem exists_semiSplit :
    Nonempty (SemiSplit (openExtend (G := G) j hj ho) (closedRestrict i hi hc)) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := haar
  obtain ⟨D⟩ := exists_averageData i μ hc
  have hij (y : Y₁) : i y ∉ range j := by
    have h : i y ∈ (range j)ᶜ := hr ▸ mem_range_self y
    exact h
  let L : (fn (G := G) Y₁).alg.carrier →ₗ[ℂ] (fn (G := G) Y).alg.carrier :=
    { toFun := fun f => ofValue (average μ i D hi (value f))
      map_add' := fun a b => Subtype.ext (map_add (average μ i D hi) (value a) (value b))
      map_smul' := fun r a => Subtype.ext (map_smul (average μ i D hi) r (value a)) }
  have hL (f) : ‖L f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    exact norm_average μ i hi D (value f)
  refine ⟨{
    lift := L.mkContinuous 1 hL
    injective := fun a b h => value_injective (ZeroAtInftyContinuousMap.ext fun y => by
      rw [← openExtend_value j hj ho a y, ← openExtend_value j hj ho b y, h])
    exact := fun x => ⟨fun hx => ?_, fun ⟨a, ha⟩ => ?_⟩
    proj_lift := fun f => value_injective (ZeroAtInftyContinuousMap.ext fun y =>
      average_section μ i hi D (value f) y)
    norm_lift := fun f => norm_average μ i hi D (value f)
    lift_action := fun g f => value_injective (average_action μ i hi D g (value f))
    positive := fun n y x => ?_ }⟩
  · have hv (p : Y) (hp : p ∉ range j) : value x p = 0 := by
      have h : p ∈ range i := by
        rw [hr]
        exact hp
      obtain ⟨q, rfl⟩ := h
      have h1 := closedRestrict_value i hi hc x q
      rw [hx] at h1
      exact h1.symm
    refine ⟨ofValue (restrictClosedC0Hom ho.isEmbedding.toHomeomorph.isClosedEmbedding
      (restrictSupportedC0 (value x) hv)), value_injective ?_⟩
    refine ZeroAtInftyContinuousMap.ext fun p => ?_
    by_cases hp : p ∈ range j
    · obtain ⟨q, rfl⟩ := hp
      exact openExtend_value j hj ho _ q
    · rw [openExtend_value_notMem j hj ho _ p hp, hv p hp]
  · rw [← ha]
    refine value_injective (ZeroAtInftyContinuousMap.ext fun q => ?_)
    exact openExtend_value_notMem j hj ho a (i q) (hij q)
  · let T : (fn (G := G) Y).alg.carrier :=
      ∑ a, ∑ b, star (x a) * (L.mkContinuous 1 hL) (star (y a) * y b) * x b
    have hT (p : Y) : 0 ≤ value T p := by
      let X (a : Fin n) : ℂ := value (x a) p
      let w : C₀(Y₁, ℂ) := ∑ b, X b • value (y b)
      have hw : star w * w =
          ∑ a, ∑ b, (star (X a) * X b) • (star (value (y a)) * value (y b)) := by
        rw [star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [star_smul, smul_mul_smul_comm]
      have h1 : average μ i D hi (star w * w) =
          ∑ a, ∑ b, (star (X a) * X b) •
            average μ i D hi (star (value (y a)) * value (y b)) := by
        rw [hw]
        simp only [_root_.map_sum, map_smul]
      let V : (fn (G := G) Y).alg.carrier →+ ℂ :=
        ⟨⟨fun f => value f p, rfl⟩, fun _ _ => rfl⟩
      let W : C₀(Y, ℂ) →+ ℂ := ⟨⟨fun f => f p, rfl⟩, fun _ _ => rfl⟩
      have h2 : V T = W (average μ i D hi (star w * w)) := by
        rw [h1]
        simp only [T, _root_.map_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact mul_right_comm (star (X a))
          (average μ i D hi (star (value (y a)) * value (y b)) p) (X b)
      change 0 ≤ V T
      rw [h2]
      exact average_positive μ i hi D _ (fun q => star_mul_self_nonneg (w q)) p
    obtain ⟨z, hz⟩ := exists_eq_star_mul_self (value T) hT
    exact ⟨ofValue z, value_injective hz⟩

theorem pairExcision : PairExcision.{u, v} G := by
  intro Y Y₀ Y₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j hj ho i hi hc hr h
  obtain ⟨E⟩ := exists_semiSplit j hj ho i hi hc hr
  have he : coneInclusion (openExtend j hj ho) (closedRestrict i hi hc) h = E.coneInclusion :=
    EquivHom.ext fun _ => Subtype.ext rfl
  rw [he]
  infer_instance

end Bost.KK.Excision
