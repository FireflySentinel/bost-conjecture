module

public import Bost.KK.ScalarIndex.MatrixUnitization
public import Bost.KK.ScalarIndex.CStarUnitization
public import Bost.KK.ScalarIndex.ZeroAxisIndex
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

local instance zeroAxisCornerCStar : Fact (IsCStar 𝕜 U) := ⟨unitization_isCStar B⟩
local instance zeroAxisCornerSeparable : SeparableSpace U :=
  (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).symm.surjective.denseRange.separableSpace
    (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).symm.continuous

local notation "fromU" => (AlgEquiv.symm (unitizationAlgEquiv 𝕜) : Unitization 𝕜 B ≃ₐ[𝕜] BanachUnitization 𝕜 B)

section CompactMatrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (e : κ ≃ Fin n)

theorem indexMatrix_ofMatrix (m : Matrix κ κ U) :
    indexMatrix B e (compactOfMatrix U κ m) = Matrix.reindex e e (m.map fromU) := by
  apply Matrix.ext
  intro i j
  rw [indexMatrix_apply, compactMatrixEntry_of]
  rfl

theorem indexMatrix_corner [NeZero n] (a : B) :
    indexMatrix B e (((freeCorner (𝕜 := 𝕜) (G := singletonGroup) B κ (e.symm 0)).corner.comp
      (freeMatrixInclusion B κ)).toHom a) = (corner (𝕜 := 𝕜) n a).map (includeIdeal 𝕜) := by
  change indexMatrix B e ((freeCompactMap B κ U (unitizationInclusion (G := singletonGroup) B).toHom).toHom
    ((freeCorner B κ (e.symm 0)).corner.toHom a)) = _
  have hc : (freeCorner (𝕜 := 𝕜) (G := singletonGroup) B κ (e.symm 0)).corner.toHom a =
      compactOfMatrix (𝕜 := 𝕜) (G := singletonGroup) B κ (Matrix.single (e.symm 0) (e.symm 0) a) :=
    (compactOfMatrix_single (𝕜 := 𝕜) (G := singletonGroup) B κ (e.symm 0) a).symm.trans
      (congrArg (compactOfMatrix (𝕜 := 𝕜) (G := singletonGroup) B κ) (by congr!))
  refine (congrArg (indexMatrix B e) ((congrArg (freeCompactMap B κ U
    (unitizationInclusion (G := singletonGroup) B).toHom).toHom hc).trans
      (freeCompactMap_ofMatrix B κ U (unitizationInclusion (G := singletonGroup) B).toHom _))).trans ?_
  rw [indexMatrix_ofMatrix]
  change Matrix.reindex e e (((Matrix.single (e.symm 0) (e.symm 0) a).map
    (unitizationInclusion (G := singletonGroup) B).toHom).map fromU) =
    (Matrix.single 0 0 a : Matrix (Fin n) (Fin n) B).map (includeIdeal 𝕜)
  simp only [Matrix.map_single]
  apply Matrix.ext
  intro i j
  change (Matrix.single (e.symm 0) (e.symm 0) (includeIdeal 𝕜 a) : Matrix κ κ V) (e.symm i) (e.symm j) =
    (Matrix.single 0 0 (includeIdeal 𝕜 a) : Matrix (Fin n) (Fin n) V) i j
  simp only [Matrix.single, Matrix.of_apply, e.symm.injective.eq_iff]

end CompactMatrix

end Bost.KK.ScalarIndex
