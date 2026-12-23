module

public import Bost.KK.ScalarIndex.MatrixUnitization
public import Bost.KK.ScalarIndex.PullbackClass
public import Bost.KK.Descent.Factorization.SplitExact
public import Bost.KK.RealCStar.IsometricHom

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
local notation "J" => Kernel.sub q
local notation "S" => sumModule H H
local notation "N" => Kernel.selfModule q
local notation "W" => sumModule N N

local instance relativeMatrixCStar : Fact (IsCStar 𝕜 U) := ⟨unitization_isCStar B⟩
local instance relativeMatrixSeparable : SeparableSpace U :=
  (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).symm.surjective.denseRange.separableSpace
    (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).symm.continuous
local instance relativeMatrixKernelCStar : Fact (IsCStar 𝕜 J) := ⟨Kernel.kernelIsCStar q⟩
attribute [local instance] matrixScalarCStar

local notation "Y" => freeCompactObj (𝕜 := 𝕜) (G := G) U ι

local instance (priority := high) relativeMatrixSMulY : SMul 𝕜 (Y).alg.carrier :=
  (GAlgebra.normedSpace (Obj.alg (Y))).toSMul

def unitizedProjectionHom (m : Matrix ι ι U) (hm : m*m=m) :
    EquivHom (scalarObj.{u,v} 𝕜 G) Y := by
  let n := unitizedMatrixOrthogonal B ι m
  let L := unitalMatrixAdj (𝕜 := 𝕜) U ι n
  have hl : L*L=L := by
    rw [← map_mul,unitizedMatrixOrthogonal_idem B ι m hm]
  have hs : star L=L := by
    rw [← unitalMatrixAdj_star (𝕜 := 𝕜),unitizedMatrixOrthogonal_star B ι m hm]
  exact freeProjectionHom (𝕜 := 𝕜) (G := G) U ι L hl hs (unitalMatrixAdj_compact (𝕜 := 𝕜) U ι L)

theorem unitizedProjectionHom_apply (m : Matrix ι ι U) (hm : m*m=m)
    (a : (scalarObj.{u,v} 𝕜 G).alg.carrier) :
    (unitizedProjectionHom B ι m hm).toHom a =
      (scalarDown 𝕜 G a) • compactOfMatrix (𝕜 := 𝕜) (G := G) U ι (unitizedMatrixOrthogonal (𝕜 := 𝕜) B ι m) := rfl

theorem unitizedProjectionHom_diff (a b : Matrix ι ι U) (ha : a*a=a) (hb : b*b=b)
    (hab : ∀ i j,(a i j).fst=(b i j).fst) (z : (scalarObj.{u,v} 𝕜 G).alg.carrier) :
    (unitizedProjectionHom B ι a ha).toHom z - (unitizedProjectionHom B ι b hb).toHom z ∈ J := by
  have ho : (q).toHom (compactOfMatrix (𝕜 := 𝕜) (G := G) U ι (unitizedMatrixOrthogonal (𝕜 := 𝕜) B ι a)) =
      (q).toHom (compactOfMatrix (𝕜 := 𝕜) (G := G) U ι (unitizedMatrixOrthogonal (𝕜 := 𝕜) B ι b)) :=
    (freeCompactMap_ofMatrix (𝕜 := 𝕜) (G := G) U ι (scalarObj.{u,v} 𝕜 G).alg.carrier
      (unitizationQuotient.{u,v} (𝕜 := 𝕜) (G := G) B).toHom _).trans
      ((congrArg (compactOfMatrix (𝕜 := 𝕜) (G := G) (scalarObj.{u,v} 𝕜 G).alg.carrier ι)
        (unitizedMatrixOrthogonal_quotient B ι a b ha hb hab)).trans
      (freeCompactMap_ofMatrix (𝕜 := 𝕜) (G := G) U ι (scalarObj.{u,v} 𝕜 G).alg.carrier
        (unitizationQuotient.{u,v} (𝕜 := 𝕜) (G := G) B).toHom _).symm)
  refine (Kernel.mem_sub _ _).mpr ((map_sub (q).toHom _ _).trans (sub_eq_zero.mpr ?_))
  exact (congrArg (q).toHom (unitizedProjectionHom_apply B ι a ha z)).trans
    ((map_smul (q).toHom _ _).trans ((congrArg (scalarDown 𝕜 G z • ·) ho).trans
      ((map_smul (q).toHom _ _).symm.trans (congrArg (q).toHom (unitizedProjectionHom_apply B ι b hb z)).symm)))

end Bost.KK.ScalarIndex
