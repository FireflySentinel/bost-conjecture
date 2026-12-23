module

public import Bost.LocallyCompact.CosetKernelEntry

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace Bost.LocallyCompact

variable {G X Y R : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MulAction G X] [TopologicalSpace X] [ContinuousSMul G X] [DiscreteTopology X]
  [Countable X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] {m l : ℕ}

def jointBlock (o : X) (initial : Fin (l+1) → X) (k : LabelKey X m l) :
    Set ((Fin (m+1) → HaarLabel G) × (Fin m → NNReal)) :=
  Prod.fst ⁻¹' labelBlock o initial k

theorem measurable_cosetChartRead (o : X) (initial : Fin (l+1) → X)
    (F : LabelKey X m l → (Fin m → NNReal) → Y) (hF : ∀ k, Measurable (F k)) :
    Measurable (fun z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) => F (labelKey o initial z.1) z.2) := by
  intro C hC
  have he : (fun z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) => F (labelKey o initial z.1) z.2) ⁻¹' C =
      ⋃ k : LabelKey X m l, cosetColumnCell (G := G) o initial k (F k) C := by
    ext z
    simp only [mem_preimage,mem_iUnion,cosetColumnCell,mem_prod,labelBlock,mem_singleton_iff]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,h₁,h₂⟩ => h₁.symm ▸ h₂⟩
  rw [he]
  exact MeasurableSet.iUnion (fun k => (measurableSet_labelBlock (G := G) o initial k).prod (hF k hC))

omit [CompleteSpace R] in
theorem hasSum_integral_cosetChart (o : X) (initial : Fin (l+1) → X)
    (μ : Measure ((Fin (m+1) → HaarLabel G) × (Fin m → NNReal)))
    {f : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) → R} (hf : Integrable f μ)
    {V : Set ((Fin (m+1) → HaarLabel G) × (Fin m → NNReal))} (hV : MeasurableSet V) :
    HasSum (fun k : LabelKey X m l => ∫ z in jointBlock o initial k ∩ V, f z ∂μ) (∫ z in V, f z ∂μ) := by
  have hd : Pairwise (fun k k' : LabelKey X m l => Disjoint (jointBlock (G := G) o initial k ∩ V)
      (jointBlock o initial k' ∩ V)) := by
    intro k k' h
    exact Set.disjoint_left.mpr (fun z hz hz' =>
      (Set.disjoint_left.mp (pairwiseDisjoint_labelBlock (G := G) o initial h)) hz.1 hz'.1)
  have hm (k : LabelKey X m l) : MeasurableSet (jointBlock (G := G) o initial k ∩ V) :=
    (measurable_fst (measurableSet_labelBlock (G := G) o initial k)).inter hV
  have hcover : (⋃ k : LabelKey X m l, jointBlock (G := G) o initial k ∩ V) = V := by
    ext z
    exact ⟨fun h => (mem_iUnion.mp h).choose_spec.2,
      fun h => mem_iUnion.mpr ⟨labelKey o initial z.1,rfl,h⟩⟩
  simpa only [hcover] using hasSum_integral_iUnion hm hd hf.integrableOn

omit [CompleteSpace R] in
theorem summable_norm_integral_cosetChart (o : X) (initial : Fin (l+1) → X)
    (μ : Measure ((Fin (m+1) → HaarLabel G) × (Fin m → NNReal)))
    {f : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) → R} (hf : Integrable f μ)
    {V : Set ((Fin (m+1) → HaarLabel G) × (Fin m → NNReal))} (hV : MeasurableSet V) :
    let J := fun k : LabelKey X m l => ‖∫ z in jointBlock o initial k ∩ V, f z ∂μ‖
    Summable J ∧ (∑' k, J k) ≤ ∫ z in V, ‖f z‖ ∂μ := by
  dsimp only
  have h := hasSum_integral_cosetChart o initial μ hf.norm hV
  have hm (k : LabelKey X m l) :
      ‖∫ z in jointBlock o initial k ∩ V, f z ∂μ‖ ≤ ∫ z in jointBlock o initial k ∩ V, ‖f z‖ ∂μ :=
    norm_integral_le_integral_norm _
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm h.summable
  exact ⟨hs,(hs.tsum_le_tsum hm h.summable).trans_eq h.tsum_eq⟩

end Bost.LocallyCompact
