module

public import Bost.LocallyCompact.HaarTimeSplice
public import Bost.LocallyCompact.HaarWordSeam

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "A₁" => BanachUnitization 𝕜 A
local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

def spliceTimeMeasure (m k : ℕ) (T U : ℝ) : Measure (Fin (m+k) → ℝ) :=
  volume.restrict (timeSplice m k '' (orderedTimeSimplex m T ×ˢ orderedTimeSimplex k U))

instance (m k : ℕ) (T U : ℝ) : IsFiniteMeasure (spliceTimeMeasure m k T U) := by
  unfold spliceTimeMeasure
  rw [← map_orderedTimeSplice]
  let : IsFiniteMeasure (volume.restrict (orderedTimeSimplex m T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_orderedTimeSimplex m T).measure_lt_top⟩
  let : IsFiniteMeasure (volume.restrict (orderedTimeSimplex k U)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_orderedTimeSimplex k U).measure_lt_top⟩
  infer_instance

omit [CompleteSpace V] in
private theorem timedSeam_changeVariables {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [SFinite ν]
    (m k : ℕ) (T U : ℝ) (f : (Fin (m+k) → ℝ) × Z → V) :
    let τ := (volume.restrict (orderedTimeSimplex m T)).prod (volume.restrict (orderedTimeSimplex k U))
    (∫ z : ((Fin m → ℝ) × (Fin k → ℝ)) × Z, f (timeSplice m k z.1,z.2) ∂τ.prod ν) =
      ∫ z, f z ∂(spliceTimeMeasure m k T U).prod ν := by
  dsimp only
  let τ := (volume.restrict (orderedTimeSimplex m T)).prod (volume.restrict (orderedTimeSimplex k U))
  let e := (timeSplice m k).prodCongr (MeasurableEquiv.refl Z)
  change (∫ z, f (e z) ∂τ.prod ν) = _
  have ht : (τ.prod ν).map e = (spliceTimeMeasure m k T U).prod ν := by
    change (τ.prod ν).map (Prod.map (timeSplice m k) id) = _
    rw [← Measure.map_prod_map τ ν (timeSplice m k).measurable measurable_id,Measure.map_id]
    rw [show τ.map (timeSplice m k) = spliceTimeMeasure m k T U from map_orderedTimeSplice m k T U]
  rw [← e.measurableEmbedding.integral_map,ht]

theorem integral_timedSeam (m k : ℕ) (T U : ℝ) (p : B) (hp : p*p = p)
    (before after : (Fin (m+k) → ℝ) → List (HaarLabel G))
    (L : (Fin (m+k) → ℝ) → HaarLabel G → A₁ →L[ℝ] V)
    (hL : ∀ᵐ w ∂spliceTimeMeasure m k T U, StronglyMeasurable (L w))
    (hbound : ∀ᵐ w ∂spliceTimeMeasure m k T U, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖L w x‖ ≤ M)
    (h₁ : Integrable (fun z : (Fin (m+k) → ℝ) × HaarLabel G => L z.1 z.2
      (coefficient (unitizationAction α) (taggedCoefficient α p) (before z.1++z.2::after z.1)))
      ((spliceTimeMeasure m k T U).prod (HaarLabel.measure μ)))
    (h₂ : Integrable (fun z : (Fin (m+k) → ℝ) × (HaarLabel G × HaarLabel G) => L z.1 (HaarLabel.mul z.2.1 z.2.2)
      (coefficient (unitizationAction α) (taggedCoefficient α p) (before z.1++z.2.1::z.2.2::after z.1)))
      ((spliceTimeMeasure m k T U).prod ((HaarLabel.measure μ).prod (HaarLabel.measure μ)))) :
    let τ := (volume.restrict (orderedTimeSimplex m T)).prod (volume.restrict (orderedTimeSimplex k U))
    let coef := coefficient (unitizationAction α) (taggedCoefficient α p)
    (∫ z : ((Fin m → ℝ) × (Fin k → ℝ)) × (HaarLabel G × HaarLabel G),
      let w := timeSplice m k z.1
      L w (HaarLabel.mul z.2.1 z.2.2) (coef (before w++z.2.1::z.2.2::after w))
      ∂τ.prod ((HaarLabel.measure μ).prod (HaarLabel.measure μ))) =
      ∫ z : (Fin (m+k) → ℝ) × HaarLabel G, L z.1 z.2 (coef (before z.1++z.2::after z.1))
        ∂(spliceTimeMeasure m k T U).prod (HaarLabel.measure μ) := by
  dsimp only
  let ν := (HaarLabel.measure μ).prod (HaarLabel.measure μ)
  let f (z : (Fin (m+k) → ℝ) × (HaarLabel G × HaarLabel G)) := L z.1 (HaarLabel.mul z.2.1 z.2.2)
    (coefficient (unitizationAction α) (taggedCoefficient α p) (before z.1++z.2.1::z.2.2::after z.1))
  exact (timedSeam_changeVariables ν m k T U f).trans
    (integral_coefficient_adjacent_joint α (spliceTimeMeasure m k T U) p hp before after L hL hbound h₁ h₂).symm

theorem integral_timedSeam_of_continuous_apply (m k : ℕ) (T U : ℝ) (p : B) (hp : p*p = p)
    (before after : (Fin (m+k) → ℝ) → List (HaarLabel G))
    (L : (Fin (m+k) → ℝ) → HaarLabel G → A₁ →L[ℝ] V)
    (hL : ∀ᵐ w ∂spliceTimeMeasure m k T U, ∀ a, Continuous (fun g => L w g a))
    (hbound : ∀ᵐ w ∂spliceTimeMeasure m k T U, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖L w x‖ ≤ M)
    (h₁ : Integrable (fun z : (Fin (m+k) → ℝ) × HaarLabel G => L z.1 z.2
      (coefficient (unitizationAction α) (taggedCoefficient α p) (before z.1++z.2::after z.1)))
      ((spliceTimeMeasure m k T U).prod (HaarLabel.measure μ)))
    (h₂ : Integrable (fun z : (Fin (m+k) → ℝ) × (HaarLabel G × HaarLabel G) => L z.1 (HaarLabel.mul z.2.1 z.2.2)
      (coefficient (unitizationAction α) (taggedCoefficient α p) (before z.1++z.2.1::z.2.2::after z.1)))
      ((spliceTimeMeasure m k T U).prod ((HaarLabel.measure μ).prod (HaarLabel.measure μ)))) :
    let τ := (volume.restrict (orderedTimeSimplex m T)).prod (volume.restrict (orderedTimeSimplex k U))
    let coef := coefficient (unitizationAction α) (taggedCoefficient α p)
    (∫ z : ((Fin m → ℝ) × (Fin k → ℝ)) × (HaarLabel G × HaarLabel G),
      let w := timeSplice m k z.1
      L w (HaarLabel.mul z.2.1 z.2.2) (coef (before w++z.2.1::z.2.2::after w))
      ∂τ.prod ((HaarLabel.measure μ).prod (HaarLabel.measure μ))) =
      ∫ z : (Fin (m+k) → ℝ) × HaarLabel G, L z.1 z.2 (coef (before z.1++z.2::after z.1))
        ∂(spliceTimeMeasure m k T U).prod (HaarLabel.measure μ) := by
  dsimp only
  let ν := (HaarLabel.measure μ).prod (HaarLabel.measure μ)
  let f (z : (Fin (m+k) → ℝ) × (HaarLabel G × HaarLabel G)) := L z.1 (HaarLabel.mul z.2.1 z.2.2)
    (coefficient (unitizationAction α) (taggedCoefficient α p) (before z.1++z.2.1::z.2.2::after z.1))
  exact (timedSeam_changeVariables ν m k T U f).trans
    (integral_coefficient_adjacent_joint_of_continuous_apply α (spliceTimeMeasure m k T U)
      p hp before after L hL hbound h₁ h₂).symm

end Bost.LocallyCompact.HaarWords
