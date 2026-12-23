module

public import Bost.KK.Descent.Factorization.ComparisonDefectMatrix

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar
open TripleModule

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "A" => cycleAlgebra c hc
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)
local notation "Q" => (1-evenProjection c)

local instance cycleComparisonFinalCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

section Representation
variable {𝕜' : Type} [RCLike 𝕜'] {B' : Type*} [NonUnitalNormedRing B'] [StarRing B']
  [CStarRing B'] [NormedSpace 𝕜' B'] [StarModule 𝕜' B'] (N : HilbertModule 𝕜' B')
  {A' : Type*} [NonUnitalRing A'] [StarRing A'] [Module 𝕜' A']
def adjointableRepresentation (f : A' →⋆ₙₐ[𝕜'] N.adjointable) :
    A' →ₙₐ[𝕜'] (N.V →L[𝕜'] N.V) :=
  N.adjointable.val.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom
theorem adjointableRepresentation_star (f : A' →⋆ₙₐ[𝕜'] N.adjointable) (a : A') :
    N.IsAdjoint (adjointableRepresentation N f a) (adjointableRepresentation N f (star a)) := by
  change N.IsAdjoint (f a).val (f (star a)).val
  rw [map_star f a]
  exact N.isAdjoint_star (f a)
end Representation

def comparisonCycle : (cycleObject c hc).Cycle Y where
  toKasparovCycle :=
    { E := TripleModule.equiv c.E
      countablyGenerated := Group.sum_countablyGenerated c.countablyGenerated
        (Group.sum_countablyGenerated c.countablyGenerated c.countablyGenerated)
      grading := comparisonGrading c
      grading_star := comparisonGrading_star c
      grading_square := comparisonGrading_sq c
      grading_equivariant g := by
        change (TripleModule.equiv c.E).translate g (matrix (M) comparisonGrade)=matrix (M) comparisonGrade
        exact (matrix_translate c.E g _).trans
          (congrArg (matrix (M)) (comparisonGrade_map (translateAction c g).toRingHom))
      representation := adjointableRepresentation W (comparisonAdjRep c hc)
      representation_star := adjointableRepresentation_star W (comparisonAdjRep c hc)
      representation_bound := comparisonAdjRep_norm c hc
      representation_even a := congrArg Subtype.val (comparisonGrading_even c hc a)
      representation_equivariant g a := congrArg Subtype.val (comparisonAdjRep_equivariant c hc g a)
      operator := comparisonOp c
      operator_odd := comparisonOp_odd c
      compact_commutator := comparison_commutator c hc
      compact_square := comparison_square c hc
      compact_adjoint a := by
        rw [comparisonOp_star,sub_self,zero_mul]
        exact (W).compactOperators.zero_mem
      compact_equivariance g a := comparison_equivariance_compact c hc a g }
  continuous_domain := inferInstance
  continuous_codomain := inferInstance
  continuous_module := by
    constructor
    intro x
    have h := c.continuous_module
    exact (Group.prodToSum (M) (Group.sumModule (M) (M))).continuous.comp
      ((h.continuous_orbit x.1).prodMk ((Group.prodToSum (M) (M)).continuous.comp
        ((h.continuous_orbit x.2.1).prodMk (h.continuous_orbit x.2.2))))
  continuous_equivariance_defect := comparison_equivariance_continuous c hc

end Bost.KK.Factorization
