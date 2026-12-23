module

public import Bost.LocallyCompact.HaarRegularUnitCompact
public import Bost.Analytic.NonUnitalKFunctoriality

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.LocallyCompact

set_option backward.isDefEq.respectTransparency false

section Isometry

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {B C : Type*} [NonUnitalNormedRing B] [NonUnitalNormedRing C]
    [NormedSpace 𝕜 B] [NormedSpace 𝕜 C]
    [IsScalarTower 𝕜 B B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 B B] [SMulCommClass 𝕜 C C]

def kEquivOfIsometricSurjection (f : B →ₙₐ[𝕜] C) (hf : Isometry f) (hs : Function.Surjective f) (j : ℤ) :
    NonUnitalK 𝕜 (I := B) j ≃+ NonUnitalK 𝕜 (I := C) j :=
  AddEquiv.ofBijective (nonUnitalKComparisonMap f hf.continuous j)
    (nonUnitalKComparisonMap_bijective f hf.isEmbedding hs hf.continuous j)

end Isometry

variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G)
    [IsMulLeftInvariant μ] [SFinite μ] (M : ContinuousLength G)

local notation "W" => WeightedHaarCrossedProduct α μ M
local notation "E" => haarDescendedBanachPair α μ M (regularPair 𝕜 A)
local instance descendedUnitCompactNormedSpace : NormedSpace 𝕜 (E).compactOperatorAlgebra := by
  letI : NormedSpace 𝕜 (E).moduleOperatorAlgebra := Submodule.normedSpace (E).moduleOperatorAlgebra.toSubmodule
  exact Submodule.normedSpace (E).compactOperatorAlgebra.toSubmodule

local instance descendedUnitCompactScalarTower : IsScalarTower 𝕜 (E).compactOperatorAlgebra (E).compactOperatorAlgebra :=
  ⟨fun r a b => Subtype.ext (smul_assoc r a.val b.val)⟩

local instance descendedUnitCompactScalarComm : SMulCommClass 𝕜 (E).compactOperatorAlgebra (E).compactOperatorAlgebra :=
  ⟨fun r a b => Subtype.ext (smul_comm r a.val b.val)⟩

def haarRegularUnitKEquiv
    (hApprox : ∀ (b : W) {ε : ℝ}, 0 < ε → ∃ e : W, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε) (j : ℤ) :=
  @kEquivOfIsometricSurjection 𝕜 _ _ _ W (E).compactOperatorAlgebra _ _ _
    (descendedUnitCompactNormedSpace α μ M) _ (descendedUnitCompactScalarTower α μ M)
    _ (descendedUnitCompactScalarComm α μ M)
    (haarRegularUnitCompactAction α μ M hApprox) (haarRegularUnitCompactAction_isometry α μ M hApprox)
    (haarRegularUnitCompactAction_surjective α μ M hApprox) j

theorem haarRegularUnitKNormalization_act
    (hApprox : ∀ (b : W) {ε : ℝ}, 0 < ε → ∃ e : W, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε)
    (j : ℤ) (x : NonUnitalK 𝕜 (I := W) j) :
    (haarRegularUnitKEquiv α μ M hApprox j).symm
      ((haarRegularUnitKEquiv α μ M hApprox j).toAddMonoidHom x) = x :=
  (haarRegularUnitKEquiv α μ M hApprox j).symm_apply_apply x

end Bost.LocallyCompact
