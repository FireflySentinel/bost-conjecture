module

public import Bost.KK.ScalarIndex.CStarUnitization
public import Bost.KK.ScalarIndex.Object

@[expose] public noncomputable section

open TopologicalSpace

namespace Bost.KK.ScalarIndex

open Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] [SeparableSpace B]

local instance unitizationObjectCStar : Fact (IsCStar 𝕜 (Unitization 𝕜 B)) :=
  ⟨unitization_isCStar B⟩

local instance unitizationObjectSeparable : SeparableSpace (Unitization 𝕜 B) :=
  (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).symm.surjective.denseRange.separableSpace
    (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).symm.continuous

abbrev unitizationObj : Obj.{u} 𝕜 G :=
  trivialCoeffObj (𝕜 := 𝕜) (G := G) (Unitization 𝕜 B)

def unitizationInclusion : EquivHom (trivialCoeffObj (𝕜 := 𝕜) (G := G) B) (unitizationObj B) :=
  ⟨Unitization.inrNonUnitalStarAlgHom 𝕜 B,fun _ _ => rfl⟩

def unitizationQuotient : EquivHom (unitizationObj (𝕜 := 𝕜) (G := G) B) (scalarObj.{u,v} 𝕜 G) where
  toHom :=
    { toFun := fun x => ULift.up x.fst
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl
      map_smul' _ _ := rfl
      map_star' _ := rfl }
  equivariant _ _ := rfl

end Bost.KK.ScalarIndex
