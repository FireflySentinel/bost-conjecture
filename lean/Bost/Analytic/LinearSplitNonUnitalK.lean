module

public import Bost.Analytic.LinearSplitKExact
public import Bost.Analytic.SplitCoefficientK

@[expose] public section

noncomputable section
open WithLp Topology

namespace Bost.Analytic

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {I E Q : Type*} [NonUnitalNormedRing I] [NonUnitalNormedRing E] [NonUnitalNormedRing Q]
    [NormedSpace 𝕜 I] [NormedSpace 𝕜 E] [NormedSpace 𝕜 Q] [CompleteSpace E]
    [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q]

omit [CompleteSpace E] in
def unitizedLift (s : Q → E) (z : BanachUnitization 𝕜 Q) : BanachUnitization 𝕜 E :=
  (unitCoords (𝕜 := 𝕜) E).symm ((unitCoords (𝕜 := 𝕜) Q z).1, s (unitCoords (𝕜 := 𝕜) Q z).2)

omit [CompleteSpace E] [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem continuous_unitizedLift {s : Q → E} (hs : Continuous s) :
    Continuous (unitizedLift (𝕜 := 𝕜) s) :=
  (unitCoords (𝕜 := 𝕜) E).symm.continuous.comp
    ((unitCoords (𝕜 := 𝕜) Q).continuous.fst.prodMk (hs.comp (unitCoords (𝕜 := 𝕜) Q).continuous.snd))

omit [CompleteSpace E] [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem unitizedLift_zero {s : Q → E} (hs₀ : s 0 = 0) : unitizedLift (𝕜 := 𝕜) s 0 = 0 := by
  apply (unitCoords (𝕜 := 𝕜) E).injective
  rw [show unitCoords (𝕜 := 𝕜) E (unitizedLift s 0) = (0, s 0) from
    (unitCoords (𝕜 := 𝕜) E).apply_symm_apply _, hs₀]
  rfl

omit [CompleteSpace E] [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem unitizedComparison_unitizedLift (q : E →ₙₐ[𝕜] Q) (hq : Continuous q) {s : Q → E}
    (hsq : ∀ a, q (s a) = a) (z : BanachUnitization 𝕜 Q) :
    unitizedComparisonContinuous q hq (unitizedLift (𝕜 := 𝕜) s z) = z := by
  apply (unitCoords (𝕜 := 𝕜) Q).injective
  have he (w : BanachUnitization 𝕜 E) : unitCoords (𝕜 := 𝕜) Q (unitizedComparisonContinuous q hq w) =
      Prod.map id q (unitCoords (𝕜 := 𝕜) E w) :=
    congrArg Unitization.toProd (unitizedComparison_apply q w)
  rw [he, show unitCoords (𝕜 := 𝕜) E (unitizedLift s z) =
    ((unitCoords (𝕜 := 𝕜) Q z).1, s (unitCoords (𝕜 := 𝕜) Q z).2) from
      (unitCoords (𝕜 := 𝕜) E).apply_symm_apply _]
  exact Prod.ext rfl (hsq _)

theorem exists_nonUnitalK_preimage_of_linearSplit
    (i : I →ₙₐ[𝕜] E) (q : E →ₙₐ[𝕜] Q) (hi : IsEmbedding i) (hq : Continuous q)
    (hzero : ∀ x, q (i x) = 0) (hlift : ∀ x, q x = 0 → ∃ y, i y = x)
    (s : Q → E) (hs : Continuous s) (hs₀ : s 0 = 0) (hsq : ∀ a, q (s a) = a)
    (j : ℤ) {x : NonUnitalK 𝕜 (I := E) j}
    (hx : nonUnitalKComparisonMap q hq j x = 0) :
    ∃ y : NonUnitalK 𝕜 (I := I) j, nonUnitalKComparisonMap i hi.continuous j y = x := by
  have hx' : TopK.map (unitizedComparisonContinuous q hq) j x.val = 0 := congrArg Subtype.val hx
  obtain ⟨y,hy⟩ := exists_relative_preimage_of_linearSplit (scalarQuotient 𝕜 (I := I))
    (unitizedComparisonContinuous q hq)
    (unitizedComparisonContinuous i hi.continuous) (scalarSection 𝕜 (I := Q))
    (split_unitization_square i q hi hq hzero) (unitizedComparison_isEmbedding i hi)
    (split_unitization_liftZero i q hi hq hlift) (unitizedLift s) (continuous_unitizedLift hs)
    (unitizedLift_zero hs₀) (unitizedComparison_unitizedLift q hq hsq) j hx'
  exact ⟨y,Subtype.ext hy⟩

theorem subsingleton_nonUnitalK_of_linearSplit
    (i : I →ₙₐ[𝕜] E) (q : E →ₙₐ[𝕜] Q) (hi : IsEmbedding i) (hq : Continuous q)
    (hzero : ∀ x, q (i x) = 0) (hlift : ∀ x, q x = 0 → ∃ y, i y = x)
    (s : Q → E) (hs : Continuous s) (hs₀ : s 0 = 0) (hsq : ∀ a, q (s a) = a)
    (j : ℤ) (hIdeal : Subsingleton (NonUnitalK 𝕜 (I := I) j))
    (hQuotient : Subsingleton (NonUnitalK 𝕜 (I := Q) j)) : Subsingleton (NonUnitalK 𝕜 (I := E) j) := by
  let := hIdeal
  let := hQuotient
  have h (x : NonUnitalK 𝕜 (I := E) j) : x = 0 := by
    obtain ⟨y,rfl⟩ := exists_nonUnitalK_preimage_of_linearSplit i q hi hq hzero hlift
      s hs hs₀ hsq j (x := x) (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

end Bost.Analytic
