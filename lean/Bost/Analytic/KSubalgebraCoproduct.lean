module

public import Bost.Analytic.KCoordinateCoproduct

@[expose] public noncomputable section

open Set Topology
open scoped Classical DirectSum

namespace Bost.Analytic.NonUnitalKExhaustion

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {ι A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A]
  [SMulCommClass 𝕜 A A] [CompleteSpace A] {B : ι → Type*}
  [∀ i, NonUnitalNormedRing (B i)] [∀ i, NormedSpace 𝕜 (B i)]
  [∀ i, IsScalarTower 𝕜 (B i) (B i)] [∀ i, SMulCommClass 𝕜 (B i) (B i)]
  [∀ i, CompleteSpace (B i)]

theorem subalgebra_directSum_inclusion_bijective
    (E : Finset ι → NonUnitalSubalgebra 𝕜 A)
    (hm : Monotone E) (hc : ∀ s, IsClosed (E s : Set A)) (hd : Dense (⋃ s, (E s : Set A)))
    (p : ∀ i, A →ₙₐ[𝕜] B i) (hp : ∀ i, Continuous (p i))
    (q : ∀ i, B i →ₙₐ[𝕜] A) (hq : ∀ i, Continuous (q i))
    (hdiag : ∀ i x, p i (q i x) = x)
    (hoff : ∀ {i k}, k ≠ i → ∀ x, p k (q i x) = 0)
    (hz : ∀ s i, i ∉ s → ∀ x : E s, p i x.val = 0)
    (P : ∀ s : Finset ι, E s →ₙₐ[𝕜] (∀ i : ↥s, B i.val))
    (hP : ∀ s, IsEmbedding (P s)) (hs : ∀ s, Function.Surjective (P s))
    (he : ∀ (s : Finset ι) (i : ↥s) (x : E s), P s x i = p i.val x.val)
    (j : ℤ) : Function.Bijective (DirectSum.toAddMonoid (fun i => nonUnitalKComparisonMap (q i) (hq i) j)) := by
  have hRange (s : Finset ι) :
      ((NonUnitalSubalgebraClass.subtype (E s)).range : Set A) = (E s : Set A) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  let : ∀ s, CompleteSpace (E s) := fun s => (hc s).completeSpace_coe
  let D : NonUnitalKExhaustion 𝕜 (Finset ι) A (fun s => ↥(E s)) :=
    { embed := fun s => NonUnitalSubalgebraClass.subtype (E s)
      isEmbedding := fun _ => IsEmbedding.subtypeVal
      range_mono := by
        intro s t h
        rintro _ ⟨⟨x,hx⟩,rfl⟩
        exact ⟨⟨x,hm h hx⟩,rfl⟩
      isClosed_range := fun s => by simpa only [hRange] using hc s
      dense_iUnion := by simpa only [hRange] using hd }
  exact D.directSum_inclusion_bijective p hp q hq hdiag hoff hz P hP hs he j

end Bost.Analytic.NonUnitalKExhaustion
