module

public import Bost.LocallyCompact.HaarSeparableCoefficients
public import Bost.Analytic.NonUnitalKDirectedLimit

@[expose] public section

noncomputable section
open Set TopologicalSpace Topology Bost.Analytic
open MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A]

structure SeparableCoefficientStage (α : IsometricAction 𝕜 G A) where
  algebra : NonUnitalStarSubalgebra 𝕜 A
  closed : IsClosed (algebra : Set A)
  separable : IsSeparable (algebra : Set A)
  invariant : ∀ g : G, MapsTo (α g) (algebra : Set A) (algebra : Set A)

namespace SeparableCoefficientStage

variable (α : IsometricAction 𝕜 G A)

instance [CompleteSpace A] (B : SeparableCoefficientStage α) : CompleteSpace B.algebra :=
  B.closed.completeSpace_coe

instance : PartialOrder (SeparableCoefficientStage α) :=
  PartialOrder.lift (fun B : SeparableCoefficientStage α => B.algebra) (by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
    cases h
    rfl)

def containing (S : Set A) : Set (NonUnitalStarSubalgebra 𝕜 A) :=
  {B | S ⊆ (B : Set A) ∧ IsClosed (B : Set A) ∧
    ∀ g : G, MapsTo (α g) (B : Set A) (B : Set A)}

def containingInf (S : Set A) : NonUnitalStarSubalgebra 𝕜 A where
  carrier := ⋂ B ∈ containing α S, (B : Set A)
  zero_mem' := mem_iInter₂.mpr fun B _ => zero_mem B
  add_mem' ha hb := mem_iInter₂.mpr fun B hB =>
    add_mem (mem_iInter₂.mp ha B hB) (mem_iInter₂.mp hb B hB)
  mul_mem' ha hb := mem_iInter₂.mpr fun B hB =>
    mul_mem (mem_iInter₂.mp ha B hB) (mem_iInter₂.mp hb B hB)
  smul_mem' r _ ha := mem_iInter₂.mpr fun B hB => SMulMemClass.smul_mem r (mem_iInter₂.mp ha B hB)
  star_mem' ha := mem_iInter₂.mpr fun B hB => StarMemClass.star_mem (mem_iInter₂.mp ha B hB)

omit [TopologicalSpace G] in
theorem mem_containingInf {S : Set A} {a : A} :
    a ∈ containingInf α S ↔ ∀ B ∈ containing α S, a ∈ B :=
  mem_iInter₂

variable [SeparableSpace 𝕜] [SecondCountableTopology G] [ContinuousStar A] [α.StronglyContinuous]

def hull (S : Set A) (hS : IsSeparable S) : SeparableCoefficientStage α where
  algebra := containingInf α S
  closed := isClosed_biInter fun _ h => h.2.1
  separable := by
    obtain ⟨B, hSB, hBc, hBs, hBa⟩ := exists_separable_invariant_coefficients α hS
    exact hBs.mono fun a ha => (mem_containingInf α).mp ha B ⟨hSB, hBc, hBa⟩
  invariant := by
    intro g a ha
    exact (mem_containingInf α).mpr fun B hB => hB.2.2 g ((mem_containingInf α).mp ha B hB)

theorem subset_hull {S : Set A} (hS : IsSeparable S) : S ⊆ (hull α S hS).algebra :=
  fun _ ha => (mem_containingInf α).mpr fun _ hB => hB.1 ha

theorem hull_le {S : Set A} (hS : IsSeparable S) (B : SeparableCoefficientStage α)
    (hSB : S ⊆ (B.algebra : Set A)) : hull α S hS ≤ B :=
  fun _ ha => (mem_containingInf α).mp ha B.algebra ⟨hSB, B.closed, B.invariant⟩

instance : SemilatticeSup (SeparableCoefficientStage α) where
  toPartialOrder := inferInstance
  sup B C := hull α ((B.algebra : Set A) ∪ C.algebra) (B.separable.union C.separable)
  le_sup_left B C := fun _ hx => subset_hull α (B.separable.union C.separable) (Or.inl hx)
  le_sup_right B C := fun _ hx => subset_hull α (B.separable.union C.separable) (Or.inr hx)
  sup_le B C D hBD hCD := hull_le α (B.separable.union C.separable) D (union_subset hBD hCD)

instance : OrderBot (SeparableCoefficientStage α) where
  bot := hull α ∅ (Set.countable_empty.isSeparable)
  bot_le B := hull_le α (Set.countable_empty.isSeparable) B (empty_subset _)

end SeparableCoefficientStage

variable [SeparableSpace 𝕜] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [ContinuousStar A] [NormedSpace ℝ A]
  [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

def separableCoefficientHaarExhaustion :
    NonUnitalKExhaustion 𝕜 (SeparableCoefficientStage α) (HaarCrossedProduct α μ)
      (fun B => CoefficientHaar α B.invariant μ) where
  embed B := includeCoefficientHaar α B.invariant μ
  isEmbedding B := (isometry_includeCoefficientHaar α B.invariant μ).isEmbedding
  range_mono B C h := includeCoefficientHaar_range_mono α B.invariant μ C.invariant h
  isClosed_range B := (isometry_includeCoefficientHaar α B.invariant μ).isClosedEmbedding.isClosed_range
  dense_iUnion := by
    intro x
    apply subset_closure
    obtain ⟨B, hBc, hBa, hBs, hB⟩ := exists_separable_haar_stage α μ (S := {x})
      (countable_singleton x).isSeparable
    let stage : SeparableCoefficientStage α := ⟨B, hBc, hBs, hBa⟩
    exact mem_iUnion.mpr ⟨stage, hB (mem_singleton x)⟩

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def separableCoefficientHaarKLimitEquiv (j : ℤ) :=
  (separableCoefficientHaarExhaustion α μ).limitEquiv j

end Bost.LocallyCompact
