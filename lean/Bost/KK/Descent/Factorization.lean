module

public import Bost.KK.Descent.Factorization.Reduction

@[expose] public section

noncomputable section
open CategoryTheory

namespace Bost.KK

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem nonempty_skandalisFactorization {X Y : Obj.{u} 𝕜 G} (a : X ⟶ Y) :
    Nonempty (SkandalisFactorization a) :=
  Factorization.nonempty_skandalisFactorization_of_stable a

end Bost.KK
