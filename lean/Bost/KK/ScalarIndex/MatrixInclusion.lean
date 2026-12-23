module

public import Bost.KK.ScalarIndex.MatrixCompactMap
public import Bost.KK.ScalarIndex.UnitizationObject
public import Bost.KK.Descent.Factorization.Kernel

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped Classical

namespace Bost.KK.ScalarIndex

open Analytic Statement Factorization RealCStar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] [SeparableSpace B] (ι : Type) [Fintype ι]

local notation "U" => Unitization 𝕜 B
local notation "K" => freeCompactObj (𝕜 := 𝕜) (G := G) B ι

local instance matrixUnitizationCStar : Fact (IsCStar 𝕜 U) := ⟨unitization_isCStar B⟩
local instance matrixUnitizationSeparable : SeparableSpace U :=
  (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).symm.surjective.denseRange.separableSpace
    (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).symm.continuous
local instance matrixScalarCStar : Fact (IsCStar 𝕜 (scalarObj.{u,v} 𝕜 G).alg.carrier) := ⟨(scalarObj.{u,v} 𝕜 G).admissible.2.1⟩

def freeMatrixInclusion : EquivHom K (freeCompactObj (𝕜 := 𝕜) (G := G) U ι) :=
  freeCompactMap B ι U (unitizationInclusion (G := G) B).toHom

def freeMatrixQuotient : EquivHom (freeCompactObj (𝕜 := 𝕜) (G := G) U ι)
    (freeCompactObj (𝕜 := 𝕜) (G := G) (scalarObj.{u,v} 𝕜 G).alg.carrier ι) :=
  freeCompactMap (𝕜 := 𝕜) (G := G) U ι (scalarObj.{u,v} 𝕜 G).alg.carrier (unitizationQuotient.{u,v} (𝕜 := 𝕜) (G := G) B).toHom

end Bost.KK.ScalarIndex
