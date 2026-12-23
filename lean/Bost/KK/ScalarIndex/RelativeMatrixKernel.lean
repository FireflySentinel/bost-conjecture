module

public import Bost.KK.ScalarIndex.RelativeMatrixProjection
public import Bost.KK.ScalarIndex.RelativeMatrixTransport

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap TopologicalSpace

namespace Bost.KK.ScalarIndex

open Analytic Statement Factorization Criterion.Universal _root_.Bost.KK.Group

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] [SeparableSpace B] (ι : Type) [Fintype ι]

local notation "U" => Unitization 𝕜 B
local notation "X" => trivialCoeffObj (𝕜 := 𝕜) (G := G) B
local notation "H" => freeModule (𝕜 := 𝕜) B ι
local notation "q" => freeMatrixQuotient (𝕜 := 𝕜) (G := G) B ι
local notation "K" => GAlgebra.carrier (Obj.alg (freeCompactObj (𝕜 := 𝕜) (G := G) B ι))
local notation "J" => GAlgebra.carrier (Obj.alg (Kernel.obj q))
local notation "S" => sumModule H H
local notation "N" => Kernel.selfModule q
local notation "W" => sumModule N N

local instance relativeMatrixCStarC : Fact (IsCStar 𝕜 U) := ⟨unitization_isCStar B⟩
local instance relativeMatrixSeparableC : SeparableSpace U :=
  (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).symm.surjective.denseRange.separableSpace
    (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).symm.continuous
local instance relativeMatrixKernelCStarC : Fact (IsCStar 𝕜 J) := ⟨Kernel.kernelIsCStar q⟩
local instance relativeMatrixKernelCStarRingC : CStarRing J := Kernel.kernelCStarRing q
local instance relativeMatrixKernelCompleteC : CompleteSpace (Kernel.sub q) := Kernel.kernelComplete q
attribute [local instance] matrixScalarCStar

local notation "Y" => freeCompactObj (𝕜 := 𝕜) (G := G) U ι

local instance (priority := high) relativeMatrixSMulYC : SMul 𝕜 (Y).alg.carrier :=
  (GAlgebra.normedSpace (Obj.alg (Y))).toSMul

variable (i : ι)

local notation "D" => freeCorner (𝕜 := 𝕜) (G := G) B ι i

local notation "κ" => freeMatrixKernel (𝕜 := 𝕜) (G := G) B ι
local notation "hκ" => (And.intro (freeMatrixKernel_injective (𝕜 := 𝕜) (G := G) B ι)
  (freeMatrixKernel_surjective (𝕜 := 𝕜) (G := G) B ι))
local notation "t" => transportTensor (D) (κ) (hκ)
local notation "jK" => EquivHom.comp (Criterion.Universal.CornerData.corner D) (κ)

theorem matrixKernelTensor_projection (m : Matrix ι ι U) (hm : m*m=m) (x : (H).V) (a : J) :
    (Kernel.leftSelfHom q (compactOfMatrix (𝕜 := 𝕜) (G := G) U ι (unitizedMatrixOrthogonal (𝕜 := 𝕜) B ι m))).val
      (t x a) = t ((matrixProjection B ι m).val x) a := by
  let A := unitizedMatrixOrthogonal (𝕜 := 𝕜) B ι m
  let T : (D).E.hilbert.adjointable := matrixProjection B ι m
  let L := (transportEquiv (D) (κ) (hκ)).symm a
  have hA : (matrixAdjHom B ι A : (D).E.hilbert.adjointable) = T := unitizedMatrixOrthogonal_adj B ι m hm
  have hK : matrixLeftCompact (𝕜 := 𝕜) (G := G) B ι A (transportMorita (D) x L) =
      transportMorita (D) (T.val x) L := by
    apply Subtype.ext
    exact (congrArg (fun Q : (D).E.hilbert.adjointable => Q * (transportMorita (D) x L).val) hA).trans
      (transportMorita_left (D) T x L)
  apply Subtype.ext
  change compactOfMatrix (𝕜 := 𝕜) (G := G) U ι A *
      (freeMatrixInclusion (𝕜 := 𝕜) (G := G) B ι).toHom (transportMorita (D) x L) =
    (freeMatrixInclusion (𝕜 := 𝕜) (G := G) B ι).toHom (transportMorita (D) (T.val x) L)
  exact (freeMatrixInclusion_left (𝕜 := 𝕜) (G := G) B ι A (transportMorita (D) x L)).symm.trans
    (congrArg (freeMatrixInclusion (𝕜 := 𝕜) (G := G) B ι).toHom hK)

theorem matrixKernelTensor_rep (m : Matrix ι ι U) (hm : m*m=m)
    (a : (scalarObj.{u,v} 𝕜 G).alg.carrier) (y : (H).V) (b : J) :
    (Kernel.leftSelfHom q ((unitizedProjectionHom (G := G) B ι m hm).toHom a)).val (t y b) =
      t (((scalarDown 𝕜 G a) • matrixProjection B ι m).val y) b :=
  transportTensor_smul_rep (D) (κ) (hκ) _ _ (matrixProjection B ι m) (scalarDown 𝕜 G a)
    ((congrArg (Kernel.leftSelfHom q) (unitizedProjectionHom_apply B ι m hm a)).trans
      (map_smul (Kernel.leftSelfHom q) _ _)) y b (matrixKernelTensor_projection B ι i m hm y b)

theorem matrixKernel_action (h : G) (w : J) : Kernel.action q h w=w :=
  Subtype.ext (Subtype.ext (trivialModule_translate U ι G h w.val.val))

end Bost.KK.ScalarIndex
