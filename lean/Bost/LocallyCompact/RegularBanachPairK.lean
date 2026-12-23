module

public import Bost.LocallyCompact.RegularBanachPair
public import Bost.Analytic.NonUnitalComparison

@[expose] public section

noncomputable section

namespace Bost.Analytic.BanachPair

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def comparisonKEquiv {E R : Type*}
    [NonUnitalNormedRing E] [NonUnitalNormedRing R] [NormedSpace 𝕜 E] [NormedSpace 𝕜 R]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]
    (f : E →ₙₐ[𝕜] R) (hf : Isometry f) (hs : Function.Surjective f) (j : ℤ) :
    NonUnitalK 𝕜 (I := E) j ≃+ NonUnitalK 𝕜 (I := R) j :=
  AddEquiv.ofBijective (nonUnitalKComparisonMap f hf.continuous j)
    (nonUnitalKComparisonMap_bijective f hf.isEmbedding hs hf.continuous j)

variable (𝕜) (B : Type*) [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  (hApprox : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε)

local instance regularCompactNormedSpace : NormedSpace 𝕜 (regularPair 𝕜 B).compactOperatorAlgebra := by
  let E := regularPair 𝕜 B
  letI : NormedSpace 𝕜 E.moduleOperatorAlgebra :=
    Submodule.normedSpace E.moduleOperatorAlgebra.toSubmodule
  exact Submodule.normedSpace E.compactOperatorAlgebra.toSubmodule

local instance regularCompactScalarTower : IsScalarTower 𝕜
    (regularPair 𝕜 B).compactOperatorAlgebra (regularPair 𝕜 B).compactOperatorAlgebra :=
  ⟨fun r a b => Subtype.ext (smul_assoc r a.val b.val)⟩

local instance regularCompactScalarComm : SMulCommClass 𝕜
    (regularPair 𝕜 B).compactOperatorAlgebra (regularPair 𝕜 B).compactOperatorAlgebra :=
  ⟨fun r a b => Subtype.ext (smul_comm r a.val b.val)⟩

set_option backward.isDefEq.respectTransparency false in
def regularCompactKEquiv (j : ℤ) :=
  @comparisonKEquiv 𝕜 _ _ _ B (regularPair 𝕜 B).compactOperatorAlgebra
    _ _ _ (regularCompactNormedSpace 𝕜 B) _ _ (regularCompactScalarTower 𝕜 B) (regularCompactScalarComm 𝕜 B)
    (regularCompactComparison 𝕜 B hApprox)
    (regularCompactComparison_isometry 𝕜 B hApprox)
    (regularCompactComparison_surjective 𝕜 B hApprox) j

end Bost.Analytic.BanachPair
