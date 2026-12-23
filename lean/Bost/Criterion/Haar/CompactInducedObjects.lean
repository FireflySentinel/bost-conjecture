module

public import Bost.KK.Induction
public import Bost.MeyerNest.KKCone

@[expose] public noncomputable section

open CategoryTheory Set

namespace Bost.Criterion.Haar

open KK MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]

def compactInducedComplex : ObjectProperty (Stable.Stab (KK.suspension (𝕜 := ℂ) (G := G) :
    Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G)) := fun X =>
  ∃ (L : Subgroup G) (hL : IsCompact (L : Set G)) (B : Obj.{max u v} ℂ L),
    let := hL.isClosed
    Nonempty (Stable.mk KK.suspension (B.ind L) 0 ≅ X)

end Bost.Criterion.Haar
