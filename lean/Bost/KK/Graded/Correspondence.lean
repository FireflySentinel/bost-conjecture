module

public import Bost.Analytic.GradedKasparovCycle
public import Bost.KK.RealCStar.Adjointable

@[expose] public noncomputable section

namespace Bost.Analytic

universe w

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]

structure KasparovCorrespondence (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B) where
  E : EquivariantHilbertModule.{w} β
  countablyGenerated : E.hilbert.CountablyGenerated
  representation : A →ₙₐ[𝕜] (E.hilbert.V →L[𝕜] E.hilbert.V)
  representation_star (a : A) : E.hilbert.IsAdjoint (representation a) (representation (star a))
  representation_bound (a : A) : ‖representation a‖ ≤ ‖a‖
  representation_equivariant (g : G) (a : A) : E.translateMap g (representation a) = representation (α g a)

namespace KasparovCorrespondence

variable {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
  (c : KasparovCorrespondence α β)

def repAdj (a : A) : c.E.hilbert.adjointable :=
  ⟨c.representation a,c.representation (star a),c.representation_star a⟩

omit [CStarRing A] in
theorem repAdj_star (a : A) : star (c.repAdj a)=c.repAdj (star a) :=
  Subtype.ext ((c.E.hilbert.isAdjoint_star (c.repAdj a)).unique (c.representation_star a))

def correspondenceAdjRep : A →ₙₐ[𝕜] c.E.hilbert.adjointable where
  toFun := repAdj c
  map_zero' := Subtype.ext (map_zero c.representation)
  map_add' a b := Subtype.ext (map_add c.representation a b)
  map_mul' a b := Subtype.ext (map_mul c.representation a b)
  map_smul' r a := Subtype.ext (map_smul c.representation r a)

end KasparovCorrespondence

section Graded

variable {G A B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  {κ : CoefficientGrading α} {κB : CoefficientGrading β}

abbrev GradedKasparovCycle.correspondence (c : GradedKasparovCycle κ κB) : KasparovCorrespondence α β where
  E := c.E
  countablyGenerated := c.countablyGenerated
  representation := c.representation
  representation_star := c.representation_star
  representation_bound := c.representation_bound
  representation_equivariant := c.representation_equivariant

end Graded

end Bost.Analytic
