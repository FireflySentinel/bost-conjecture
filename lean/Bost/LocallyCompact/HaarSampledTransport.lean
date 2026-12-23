module

public import Bost.LocallyCompact.HaarSampledCutRows
public import Bost.LocallyCompact.HaarPathWeights

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure Bost.Analytic
open scoped ENNReal

namespace Bost.LocallyCompact

variable {G P Y ι : Type*} [Group G] [PseudoMetricSpace P] [MulAction G P]

theorem badTransport_of_rejected_sample (q : Y → ℝ) (π : Y → P)
    (x y s : Y) (g : G) (δ : ℝ)
    (hisom : Isometry (fun p : P => g • p))
    (hq : |q y-q s| ≤ 1/100) (hπ : dist (π y) (π s) ≤ δ/4)
    (hr : ¬ ((7/10:ℝ) < q x ∧ (7/10:ℝ) < q s ∧ dist (π x) (g • π s) ≤ δ)) :
    min (q x) (q y) ≤ 0.72 ∨ (1/2)*δ ≤ dist (π x) (g • π y) := by
  by_cases hx : (7/10:ℝ) < q x
  · by_cases hs : (7/10:ℝ) < q s
    · right
      have hδ : 0 ≤ δ := by linarith [dist_nonneg (x := π y) (y := π s)]
      have hf : δ < dist (π x) (g • π s) := lt_of_not_ge (fun h => hr ⟨hx,hs,h⟩)
      have ht := dist_triangle (π x) (g • π y) (g • π s)
      rw [hisom.dist_eq] at ht
      linarith
    · left
      refine (min_le_right _ _).trans ?_
      have ht := (abs_le.mp hq).2
      linarith
  · left
    exact (min_le_left _ _).trans (by linarith [le_of_not_gt hx])

def sampledTransportSet (q : Y → ℝ) (π : Y → P) (x s : Y) (δ : ℝ) : Set G :=
  {g | (7/10:ℝ) < q x ∧ (7/10:ℝ) < q s ∧ dist (π x) (g • π s) ≤ δ}

theorem measurableSet_sampledTransportSet [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [ContinuousSMul G P] (q : Y → ℝ) (π : Y → P) (x s : Y) (δ : ℝ) :
    MeasurableSet (sampledTransportSet (G := G) q π x s δ) := by
  by_cases h : (7/10:ℝ) < q x ∧ (7/10:ℝ) < q s
  · have hc : Continuous fun g : G => dist (π x) (g • π s) :=
      continuous_const.dist (continuous_id.smul continuous_const)
    simpa only [sampledTransportSet,h.1,h.2,true_and] using measurableSet_le hc.measurable measurable_const
  · have he : sampledTransportSet (G := G) q π x s δ = ∅ := by
      ext g
      exact iff_false_intro (fun hg => h ⟨hg.1,hg.2.1⟩)
    rw [he]
    exact MeasurableSet.empty

end Bost.LocallyCompact

namespace Bost.LocallyCompact.HaarWords

open HaarCrossedProduct

variable {𝕜 G A T P Y ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]
  [MeasurableSpace T] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
  [PseudoMetricSpace P] [MulAction G P] [ContinuousSMul G P]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

theorem exists_jointSampledTransportCut (τ : Measure T) [SFinite τ] (m : ℕ)
    (a : T → 𝕜) (f : (Fin m → HaarLabel G) × T → A) (ha : Integrable a τ)
    (hf : Integrable f ((wordMeasure (HaarLabel.measure μ) m).prod τ))
    (hf₀ : ∀ t, f ((fun _ => HaarLabel.star),t) = 0)
    (read : (Fin m → HaarLabel G) × T → ι) (hread : Measurable read)
    (y : (Fin m → HaarLabel G) × T → Y) (s : ι → Y)
    (q : Y → ℝ) (π : Y → P) (x : Y) (δ : ℝ)
    (hisom : ∀ g : G, Isometry (fun p : P => g • p))
    (hq : ∀ z, |q (y z)-q (s (read z))| ≤ 1/100)
    (hπ : ∀ z, dist (π (y z)) (π (s (read z))) ≤ δ/4) :
    let ν := (wordMeasure (HaarLabel.measure μ) m).prod τ
    let atom := fun t : T => ((fun _ : Fin m => (HaarLabel.star : HaarLabel G)),t)
    let bad := {z | min (q x) (q (y z)) ≤ 0.72 ∨
      (1/2)*δ ≤ dist (π x) (HaarLabel.groupValue (taggedEndpoint m z.1) • π (y z))}
    ∃ Q Qcut : VectorMeasure ι B,
      (∀ j, Qcut {j} = restrictUnitized (measurableSet_sampledTransportSet q π x (s j) δ) (Q {j})) ∧
      ∑ j, ‖Q {j}-Qcut {j}‖ₑ ≤
        (∫⁻ t in atom ⁻¹' bad, ‖a t‖ₑ ∂τ)+(∫⁻ z in bad, ‖f z‖ₑ ∂ν) := by
  dsimp only
  let E : ι → Set G := fun j => sampledTransportSet q π x (s j) δ
  let U := {z : (Fin m → HaarLabel G) × T | HaarLabel.groupValue (taggedEndpoint m z.1) ∈ E (read z)}
  let bad := {z : (Fin m → HaarLabel G) × T | min (q x) (q (y z)) ≤ 0.72 ∨
    (1/2)*δ ≤ dist (π x) (HaarLabel.groupValue (taggedEndpoint m z.1) • π (y z))}
  obtain ⟨Q,Qcut,hQc,hV⟩ := exists_jointFiniteColumnCut α τ m a f ha hf hf₀ read hread E
    (fun j => measurableSet_sampledTransportSet q π x (s j) δ)
  refine ⟨Q,Qcut,hQc,hV.trans ?_⟩
  have hsub : Uᶜ ⊆ bad := fun z hz =>
    badTransport_of_rejected_sample q π x (y z) (s (read z)) _ δ (hisom _) (hq z) (hπ z) hz
  exact add_le_add (lintegral_mono_set (preimage_mono hsub)) (lintegral_mono_set hsub)

end Bost.LocallyCompact.HaarWords
