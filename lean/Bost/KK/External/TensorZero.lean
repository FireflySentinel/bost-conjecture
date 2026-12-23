module

public import Bost.KK.External.CategoryClass
public import Bost.KK.Zero

@[expose] public noncomputable section

open Bost.Analytic Bost.Statement Bost.KK OAI.WeakPureInfiniteness CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Bost.KK.External

universe u v

variable {A B D : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] [SeparableSpace A] [SeparableSpace B] [SeparableSpace D]

omit [SeparableSpace A] [SeparableSpace B] [SeparableSpace D] in
theorem minimalMapBoth_zero_left :
    minimalMapBoth (0 : A →⋆ₙₐ[ℂ] B) (NonUnitalStarAlgHom.id ℂ D) = 0 := by
  apply minimalMap_ext
  intro a d
  rw [minimalMapBoth_elementary]
  change minimalElementary (0 : B) d = 0
  apply Subtype.ext
  exact map_zero ((spatialBilinear B D).flip d)

theorem tensorMap_zero_left :
    tensorMap (0 : A →⋆ₙₐ[ℂ] B) (NonUnitalStarAlgHom.id ℂ D) = 0 := by
  rw [tensorMap,minimalMapBoth_zero_left]
  apply NonUnitalStarAlgHom.ext
  intro b
  change shrinkUp (0 : MinimalTensor B D) = 0
  exact map_zero shrinkUp

end Bost.KK.External

namespace Bost.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem tensorClassMap_zero (D X Y : Obj.{u} ℂ G) :
    tensorClassMap D (0 : X ⟶ Y) = 0 := by
  rw [← ofHom_zero X Y,tensorClassMap_ofHom]
  have h : Obj.tensorRightHom D (EquivHom.zero X Y) = EquivHom.zero (X.tensor D) (Y.tensor D) := by
    apply EquivHom.ext
    intro b
    have hz := DFunLike.congr_fun (External.tensorMap_zero_left
      (A := X.alg.carrier) (B := Y.alg.carrier) (D := D.alg.carrier)) b
    exact hz
  rw [h,ofHom_zero]

theorem tensorObj_isZero_left (D X : Obj.{u} ℂ G) (hX : IsZero X) : IsZero (X.tensor D) :=
  (IsZero.iff_id_eq_zero _).mpr ((tensorClassMap_id D X).symm.trans
    ((congrArg (tensorClassMap D) ((IsZero.iff_id_eq_zero _).mp hX)).trans (tensorClassMap_zero D X X)))

end Bost.KK
