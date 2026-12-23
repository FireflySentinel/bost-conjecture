module

public import Bost.LocallyCompact.CosetLabels
public import Bost.LocallyCompact.HaarUnitizedWords

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open scoped NNReal

namespace Bost.LocallyCompact

variable {𝕜 G A X Y : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [MulAction G X] [TopologicalSpace X]
  [ContinuousSMul G X] [Countable X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ]

variable {m l : ℕ}

def cosetColumnCell (o : X) (initial : Fin (l+1) → X) (k : LabelKey X m l)
    (sampleColumn : (Fin m → NNReal) → Y) (C : Set Y) : Set ((Fin (m+1) → HaarLabel G) × (Fin m → NNReal)) :=
  (labelBlock o initial k) ×ˢ (sampleColumn ⁻¹' C)

omit [T2Space G] in
theorem measurableSet_cosetColumnCell (o : X) (initial : Fin (l+1) → X) (k : LabelKey X m l)
    {sampleColumn : (Fin m → NNReal) → Y} (hs : Measurable sampleColumn) {C : Set Y} (hC : MeasurableSet C) :
    MeasurableSet (cosetColumnCell (G := G) o initial k sampleColumn C) :=
  (measurableSet_labelBlock o initial k).prod (hs hC)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [TopologicalSpace X] [ContinuousSMul G X] in
omit [T2Space G] [Countable X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] in
theorem cosetColumnCell_read (o : X) (initial : Fin (l+1) → X) (k : LabelKey X m l)
    (old : Fin l → ℝ) (read : Timeline X → Y) (C : Set Y)
    {u : Fin (m+1) → HaarLabel G} {t : Fin m → NNReal}
    (hu : u ∈ labelBlock o initial k) :
    let p : Timeline X := ⟨initial 0, List.ofFn fun i => (old i, initial i.succ)⟩
    let v : Timeline.Segments X := List.ofFn fun i => (t i, addedLabels o u i)
    (u,t) ∈ cosetColumnCell o initial k (fun t => read (normalizedWindow k old t)) C ↔
      read (Timeline.normalize (HaarWords.groupEndpoint (m+1) u) v.length (p.extendAt 0 v)) ∈ C := by
  dsimp only
  rw [normalize_word_eq_window]
  have he : labelKey o initial u = k := Set.mem_singleton_iff.mp hu
  rw [he]
  exact ⟨fun h => h.2, fun h => ⟨hu,h⟩⟩

theorem exists_cosetColumnEntry (o : X) (initial : Fin (l+1) → X) (k : LabelKey X m l)
    {sampleColumn : (Fin m → NNReal) → Y} (hs : Measurable sampleColumn)
    {C : Set Y} (hC : MeasurableSet C) (τ : Measure (Fin m → NNReal)) [SFinite τ]
    (a : (Fin m → NNReal) → 𝕜) (f : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) → A)
    (hf : Integrable f ((HaarWords.wordMeasure (HaarLabel.measure μ) (m+1)).prod τ))
    (hf₀ : ∀ t, f ((fun _ => HaarLabel.star),t) = 0) :
    let B := cosetColumnCell (G := G) o initial k sampleColumn C
    let ν := (HaarWords.wordMeasure (HaarLabel.measure μ) (m+1)).prod τ
    let b := ∫ t in (fun t => ((fun _ => HaarLabel.star),t)) ⁻¹' B, a t ∂τ
    ∃ P : BanachUnitization 𝕜 (HaarCrossedProduct α μ),
      scalarQuotient 𝕜 P = b ∧ ‖P‖ ≤ ‖b‖ + ∫ z in B, ‖f z‖ ∂ν ∧
      ∀ E : Set (HaarLabel G), MeasurableSet E →
        (∫ h in HaarLabel.ofGroup ⁻¹' E, (ofLp P).snd h ∂μ) =
          ∫ z in B ∩ (fun z => HaarWords.taggedEndpoint (m+1) z.1) ⁻¹' E, f z ∂ν :=
  HaarWords.exists_unitized_timed_word_on α μ τ (m+1) a f hf hf₀
    (measurableSet_cosetColumnCell o initial k hs hC)

end Bost.LocallyCompact
