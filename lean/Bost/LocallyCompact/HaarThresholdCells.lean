module

public import Bost.LocallyCompact.ThresholdCells
public import Bost.LocallyCompact.HaarExactPosition

@[expose] public section

noncomputable section
open scoped Classical Pointwise
open Set Filter MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

variable {𝕜 G A X ι σ : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
  [Fintype ι] [DecidableEq ι] [MulAction G X] [Fintype σ]

namespace IntervalCell

def activeRanks (rank : σ → ℕ) (shape : σ → IntervalCell) : Finset ℕ :=
  (Finset.univ.filter fun i => (shape i).active).image rank

theorem activeRanks_mono_of_face (rank : σ → ℕ) (l t u : σ → ℝ)
    (hl : ∀ i, l i < t i) (hu : ∀ i, t i < u i)
    {shape face : σ → IntervalCell} {p : σ → ℝ}
    (hf : p ∈ rectangle l t u face) (hc : p ∈ closure (rectangle l t u shape)) :
    activeRanks rank shape ⊆ activeRanks rank face := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  have hi' := active_mono_of_face l t u hl hu hf hc ((Finset.mem_filter.mp hi).2)
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩,rfl⟩

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem transport_face_le (rank : σ → ℕ) (l t u : σ → ℝ)
    (hl : ∀ i, l i < t i) (hu : ∀ i, t i < u i) (z : ι → EFin X)
    {shape face : σ → IntervalCell} {p : σ → ℝ}
    (hf : p ∈ rectangle l t u face) (hc : p ∈ closure (rectangle l t u shape)) :
    HaarCrossedProduct.transportSubalgebra (α := α) (μ := μ) (rankPosition (activeRanks rank face) z) ≤
      HaarCrossedProduct.transportSubalgebra (α := α) (μ := μ) (rankPosition (activeRanks rank shape) z) :=
  transport_rankPosition_antitone z (activeRanks_mono_of_face rank l t u hl hu hf hc)

end IntervalCell
end Bost.LocallyCompact
