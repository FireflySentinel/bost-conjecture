module

public import Definitions.LocallyCompact.KasparovGroupRestriction

@[expose] public section

noncomputable section

open TopologicalSpace

namespace Bost.Analytic

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B)

def continuousKasparovHomotopySetoid : Setoid (ContinuousKasparovCycle α β) where
  r := Relation.EqvGen (fun c d => Nonempty (ContinuousKasparovHomotopy c d))
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

abbrev ContinuousKasparovHomotopyClasses := Quotient (continuousKasparovHomotopySetoid α β)

end Bost.Analytic
