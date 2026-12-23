module

public import Mathlib.Analysis.CStarAlgebra.Unitization

@[expose] public section

noncomputable section

namespace Bost.Statement

section CStar

variable (𝕜 : Type) [RCLike 𝕜] (A : Type*) [NonUnitalNormedRing A] [StarRing A]
  [NormedSpace 𝕜 A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

def IsCStar : Prop :=
  ∀ a : A, IsUnit (1 + star (a : Unitization 𝕜 A) * (a : Unitization 𝕜 A))

end CStar

end Bost.Statement
