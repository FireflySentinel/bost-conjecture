module

public import Bost.LocallyCompact.EquivariantLinking

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {β : IsometricAction ℂ G B} [β.PreservesStar]
    (E : EquivariantHilbertModule β)

local notation "D" => E.linkingModule
local notation "Q" => (HilbertModule.nonUnitalStandard (B := B))

def compactUpperCorner (T : E.CompactEndomorphismAlgebra) : (D).CompactEndomorphismAlgebra :=
  (D).mkCompactEndomorphism (E.hilbert.firstCornerAdjointable Q (E.compactEndomorphism T))
    (E.hilbert.firstCornerOperator_mem_compact Q (E.compactEndomorphism_mem T))

def compactUpperCornerHom : E.CompactEndomorphismAlgebra →⋆ₙₐ[ℂ] (D).CompactEndomorphismAlgebra where
  toFun := E.compactUpperCorner
  map_zero' := by
    apply (D).compactEndomorphism_injective
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    let C := E.hilbert.directSumCoordinates Q
    apply C.injective
    exact Prod.ext rfl rfl
  map_add' T S := by
    apply (D).compactEndomorphism_injective
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    let C := E.hilbert.directSumCoordinates Q
    apply C.injective
    exact Prod.ext rfl (by change (0:B) = 0+0; simp)
  map_smul' r T := by
    apply (D).compactEndomorphism_injective
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    let C := E.hilbert.directSumCoordinates Q
    apply C.injective
    exact Prod.ext rfl (by change (0:B) = r • 0; simp)
  map_mul' T S := by
    apply (D).compactEndomorphism_injective
    apply Subtype.ext
    exact ContinuousLinearMap.ext (fun _ => rfl)
  map_star' T := by
    apply (D).compactEndomorphism_injective
    apply Subtype.ext
    let R := E.compactEndomorphism T
    exact (((D).hilbert.isAdjoint_star (E.hilbert.firstCornerAdjointable Q R)).unique
      (E.hilbert.firstCornerOperator_isAdjoint Q (E.hilbert.isAdjoint_star R))).symm

omit [TopologicalSpace G] in
theorem compactUpperCornerHom_equivariant (g : G) (T : E.CompactEndomorphismAlgebra) :
    E.compactUpperCornerHom (E.compactAction g T) = (D).compactAction g (E.compactUpperCornerHom T) := by
  apply (D).compactEndomorphism_injective
  exact (HilbertModule.translate_firstCornerAdjointable E (HilbertModule.standardEquivariant (β := β)) g
    (E.compactEndomorphism T)).symm

omit [TopologicalSpace G] in
theorem compactUpperCornerHom_rankOne (x y : E.hilbert.V) :
    E.compactUpperCornerHom (E.mkCompactEndomorphism (E.hilbert.adjointableRankOne x y) (E.hilbert.rankOne_mem_compact x y)) =
      E.linkingCreationCompact x * star (E.linkingCreationCompact y) := by
  apply (D).compactEndomorphism_injective
  apply Subtype.ext
  exact (E.hilbert.linkingCreation_mul_star_eq_rankOne x y).symm

end Bost.Analytic.EquivariantHilbertModule
