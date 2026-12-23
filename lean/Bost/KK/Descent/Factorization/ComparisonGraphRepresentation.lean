module

public import Bost.KK.Descent.Factorization.ComparisonRepHom

@[expose] public noncomputable section

namespace Bost.KK.Factorization
open Analytic Statement RealCStar

set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] (N : HilbertModule 𝕜 B)
  {A : Type*} [NonUnitalNormedRing A] [StarRing A] [NormedSpace 𝕜 A]
  [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (S : NonUnitalStarSubalgebra 𝕜 A) (f : A →⋆ₙₐ[𝕜] Matrix (Fin 3) (Fin 3) N.adjointable)

def tripleGraphRep : S →⋆ₙₐ[𝕜] ↥((Group.sumModule N (Group.sumModule N N)).adjointable) :=
  (tripleMatrixHom N).comp (f.comp (NonUnitalStarSubalgebraClass.subtype S))

omit [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem tripleGraphRep_apply (a : S) : tripleGraphRep N S f a=TripleModule.matrix N (f a.val) := rfl

theorem tripleGraphRep_norm [CStarRing ↥S] [CompleteSpace ↥S] (a : S) : ‖tripleGraphRep N S f a‖≤‖a‖ :=
  RealCStar.norm_map_le (adjointable_isCStar (Group.sumModule N (Group.sumModule N N))) (tripleGraphRep N S f) a

end Bost.KK.Factorization
