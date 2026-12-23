module

public import Bost.KK.ScalarIndex.RelativeMatrixPush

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

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem relativeMatrixClass_ofHom :
    cls (c) ≫ ofHom ((D).corner.comp (freeMatrixInclusion B ι)) = ofHom f - ofHom g := by
  have hc : star (c).operator = (c).operator := swapAdj_star H
  have he : (jK).comp (Kernel.incl q) = (D).corner.comp (freeMatrixInclusion B ι) :=
    EquivHom.ext fun _ => rfl
  exact cls_comp_of_push_kernelSelf q f g (unitizedProjectionHom_diff B ι m n hm hn hmn) (c) (jK) _ he hc
    (matrixKernelProjectionPush B ι i m n hm hn hmn)

end Bost.KK.ScalarIndex
