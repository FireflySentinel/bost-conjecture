module

public import Bost.KK.ScalarIndex.MatrixUnitization
public import Bost.KK.ScalarIndex.CStarUnitization
public import Bost.KK.ScalarIndex.ZeroAxisEntries
public import Bost.KK.ScalarIndex.HaarSingleton
public import Bost.KTheory.Matrix

@[expose] public noncomputable section

attribute [-instance] Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra

open TopologicalSpace CategoryTheory Matrix WithLp Bost.TopK Bost.Spec Bost.Finite Bost.KTheory
open scoped Classical Matrix.Norms.Operator unitInterval

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar Factorization Criterion.Universal _root_.Bost.KK.Group

universe u

variable {𝕜 : Type} [RCLike 𝕜]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] [SeparableSpace B]

local notation "U" => Unitization 𝕜 B
local notation "V" => BanachUnitization 𝕜 B
local notation "Y" κ => freeCompactObj (𝕜 := 𝕜) (G := singletonGroup) U κ

local instance zeroAxisUnitizationCStar : Fact (IsCStar 𝕜 U) := ⟨unitization_isCStar B⟩
local instance zeroAxisUnitizationSeparable : SeparableSpace U :=
  (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).symm.surjective.denseRange.separableSpace
    (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).symm.continuous

local notation "fromU" => (AlgEquiv.symm (unitizationAlgEquiv 𝕜) : Unitization 𝕜 B ≃ₐ[𝕜] BanachUnitization 𝕜 B)

section CompactMatrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (e : κ ≃ Fin n)

def indexMatrix : (Y κ).alg.carrier →ₙₐ[𝕜] Matrix (Fin n) (Fin n) V :=
  let f : Matrix κ κ U →ₐ[𝕜] Matrix κ κ V := (fromU).toAlgHom.mapMatrix
  ((Matrix.reindexAlgEquiv 𝕜 V e).toAlgHom.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom).comp
    (compactEntries U κ)

theorem indexMatrix_apply (T : (Y κ).alg.carrier) (i j : Fin n) :
    indexMatrix B e T i j = fromU (compactMatrixEntry U κ T (e.symm i) (e.symm j)) :=
  congrArg fromU (compactEntries_apply U κ T _ _)

theorem continuous_indexMatrix : Continuous (indexMatrix B e) := by
  apply continuous_matrix
  intro i j
  have h := (unitizationCoordinates (𝕜 := 𝕜) B).symm.continuous.comp
    (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).continuous
  exact (h.comp ((continuous_compactMatrixEntry (𝕜 := 𝕜) (G := singletonGroup) U κ).matrix_elem (e.symm i) (e.symm j))).congr
    fun a => (indexMatrix_apply B e a i j).symm

end CompactMatrix

end Bost.KK.ScalarIndex
