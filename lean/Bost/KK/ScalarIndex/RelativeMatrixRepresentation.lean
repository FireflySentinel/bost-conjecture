module

public import Bost.KK.ScalarIndex.RelativeMatrixKernel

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

attribute [local instance] relativeMatrixCStarC relativeMatrixSeparableC relativeMatrixKernelCStarC
  relativeMatrixKernelCStarRingC relativeMatrixKernelCompleteC
attribute [local instance] matrixScalarCStar

local notation "Y" => freeCompactObj (𝕜 := 𝕜) (G := G) U ι

attribute [local instance high] relativeMatrixSMulYC

variable (i : ι)

local notation "D" => freeCorner (𝕜 := 𝕜) (G := G) B ι i

local notation "κ" => freeMatrixKernel (𝕜 := 𝕜) (G := G) B ι
local notation "hκ" => (And.intro (freeMatrixKernel_injective (𝕜 := 𝕜) (G := G) B ι)
  (freeMatrixKernel_surjective (𝕜 := 𝕜) (G := G) B ι))
local notation "t" => transportTensor (D) (κ) (hκ)
local notation "jK" => EquivHom.comp (Criterion.Universal.CornerData.corner D) (κ)

variable (m n : Matrix ι ι (Unitization 𝕜 B)) (hm : m*m=m) (hn : n*n=n) (hmn : ∀ i j,(m i j).fst=(n i j).fst)

local notation "c" => scalarPullbackCycle (G := G) B (relativeProjectionCycle B ι G m n hm hn hmn)
local notation "f" => unitizedProjectionHom (G := G) B ι m hm
local notation "g" => unitizedProjectionHom (G := G) B ι n hn
local notation "d" => Kernel.kernelSelfCycle q f g (unitizedProjectionHom_diff B ι m n hm hn hmn)

theorem matrixKernel_pairRepresentation (a : (scalarObj.{u,v} 𝕜 G).alg.carrier) (w : (W).V) :
    (d).toKasparovCycle.representation a w =
      sumMk N N ((Kernel.leftSelfHom q ((f).toHom a)).val w.1) ((Kernel.leftSelfHom q ((g).toHom a)).val w.2) := rfl

theorem matrixProjection_pairRepresentation (a : (scalarObj.{u,v} 𝕜 G).alg.carrier) (w : (S).V) :
    (c).toKasparovCycle.representation a w =
      sumMk H H (((scalarDown 𝕜 G a) • matrixProjection B ι m).val w.1)
        (((scalarDown 𝕜 G a) • matrixProjection B ι n).val w.2) := rfl

theorem matrixKernel_representation (a : (scalarObj.{u,v} 𝕜 G).alg.carrier) (x : (S).V) (b : J) :
    (d).toKasparovCycle.representation a (transportPair (D) (κ) (hκ) x b) =
      transportPair (D) (κ) (hκ) ((c).toKasparovCycle.representation a x) b :=
  (matrixKernel_pairRepresentation B ι m n hm hn hmn a _).trans
    ((transportPair_rep (D) (κ) (hκ) ((scalarDown 𝕜 G a) • matrixProjection B ι m)
      ((scalarDown 𝕜 G a) • matrixProjection B ι n) (Kernel.leftSelfHom q ((f).toHom a))
      (Kernel.leftSelfHom q ((g).toHom a)) (matrixKernelTensor_rep B ι i m hm a)
      (matrixKernelTensor_rep B ι i n hn a) x b).trans
    (congrArg (fun z => transportPair (D) (κ) (hκ) z b)
      (matrixProjection_pairRepresentation B ι m n hm hn hmn a x).symm))

end Bost.KK.ScalarIndex
